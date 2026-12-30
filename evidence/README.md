# When did the predicted class change?

We ran the same [INT8 MobileNet V2 model](https://huggingface.co/onnxmodelzoo/mobilenetv2-12-int8/tree/b5c248f66acc836ca8893c58229b00d2520c388b)
on an Intel Xeon and an Apple M4 Pro. We then changed the weight encoding
on the Xeon and repeated the comparison against the original M4 Pro outputs.

| Xeon model | Same top class as M4 Pro | Different top class |
|---|---:|---:|
| Original | 70 | 30 |
| Unsigned weight control | 100 | 0 |

## Check the counts

Each row of [mobilenetv2.csv](mobilenetv2.csv) identifies one image and
the SHA-256 of the input tensor bytes. We checked that those bytes had
matching hashes on both hosts. The last three columns give the zero-based
index of the highest score among 1,000 classes. Ties go to the first index.

Compare `xeon_top` and `xeon_recoded_top` in turn with `m4_pro_top`.
For example, on `n01440764_4540.JPEG` the original predictions were
939 and 0. The Xeon control gave 0. Agreement alone cannot tell us
whether a prediction is correct.

## What we compared

- **Inputs.** We took ten images per class from the validation split of
  [Imagenette 160](https://github.com/fastai/imagenette). Within each class
  we sorted the SHA-256 hashes of the full UTF-8 archive paths, including
  `imagenette2-160/val/`, and took the first ten. This was a follow-up
  on images already tested on the Xeon.
- **Preprocessing.** Convert to RGB, resize the short side to 256 pixels
  with bilinear interpolation, round the long side down and take a centred
  224 × 224 crop. Divide by 255, subtract `[0.485, 0.456, 0.406]` and
  divide by `[0.229, 0.224, 0.225]` per channel. Use float32, channels
  first, one image per call.
- **Hosts.** ONNX Runtime 1.32.0, `CPUExecutionProvider`, one thread each
  for inter-op and intra-op work. The x86-64 Linux VM exposed AVX2 and
  AVX-512BW without VNNI. The M4 Pro ran macOS 15.4.1.
- **Control.** Add 128 to each signed weight and its zero point at all
  eligible nodes, preserving their difference and scales. The [control
  guide](../docs/MODEL.md#make-a-control) describes the `all` selection.
  A different encoding can change which implementation the runtime uses.

This comparison covers one model, two host configurations and 100 images.
The [three-byte probe](../README.md#recorded-results) is a separate test.
Neither experiment identifies the instructions used in the full model.
[ONNX Runtime’s guide](https://onnxruntime.ai/docs/performance/model-optimizations/quantization.html#when-and-why-do-i-need-to-try-u8u8)
explains why saturation can matter on some CPUs and often has little
effect on the final prediction.
