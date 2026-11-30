# Research implementation rules

This independent repository owns offline measured-PSF simulation, dataset protocols,
general spatial-spectral reconstruction, and independent task evaluation.
Current D6 priority is a working LCD simulation prototype and migration interfaces,
with A6 retained and D5.4 archived. The user authorized a once-frozen G4 test of
the existing three-seed Chromatic/Achromatic models on the 14 held-out scenes;
commit its protocol before access and never retune from test outcomes. Downstream
feasibility no longer requires successful local spectral-difference recovery.
N1 data eligibility and model selection must not depend on class
labels, face proposals, class balance or downstream scores.

Preserve originals and frozen subject/acquisition/scene splits. Keep raw/derived
faces, previews, models and machine configuration outside Git. Use explicit paths;
never import sibling repository internals. The active package is lcd_reconstruction
and must import without optional training dependencies.

Treat measured kernels as shape-only approximations until radiometry, Bayer,
spatial scales and field dependence are validated. Test an explicit forward/adjoint
pair. Numerical identity is not optical validation. Exposure-dependent DN is not
absolute spectral throughput.

The measured kernels behind the frozen 21-band protocol come from **system A**, the
LCD near-pupil prototype (2026-10-19), not from the phone. They stay frozen with it.
System B, the Axon 20's own under-display camera, has no admitted entry into any
dataset or protocol here. A physically constrained per-band model of B is being
developed in `optic_system` (see its `2026-11-30-psf-model-contract.md`); importing
its kernels is a protocol change that needs its own commit, its own stated
validation tier and its own record. It must never arrive as a side effect of model
development, and a model kernel must not be described as a measured PSF.

All bands share augmentation geometry. Fit bases/models only on training groups;
no test selection. Separate original and augmented counts. Report source confounding.
Three narrow bands are not calibrated RGB. Preserve achromatic-PSF controls.

N1's approved baseline is task-independent spatial-spectral reconstruction with
primary output [B,21,H,W], plus a mean spectrum, reprojection and quality diagnostics.
Train it without classification loss; freeze it for independent downstream task
comparisons. Low-rank compression/global taps are later ablations, not baseline
requirements. The existing D2 low-rank pilot remains historical evidence.

Review CAVE real-face ROIs as positive candidates as well as negatives; do not infer
labels from source. Keep scene groups intact and version revised annotations.
Cleaning/augmentation must preserve spectra and be checked for remaining source cues.
No hardware, mask optimization, services, schema registries or C2/C3 placeholders.
Existing initialization placeholders do not require implementation.

R (RGB recovery and mature face proposals) and N1 consume the SAME raw observation
in a future integrated experiment. They run independently; proposals select
downstream C inputs, not N1's training targets or field of view. Scalar shape-only
N1 simulations cannot establish same-RAW RGB fusion. Oracle RGB is explicitly
privileged. Do not crop measured observations without checking PSF support.
An explicit simulation-only R adapter may consume scalar observations, but its
three-channel intensity proxy is neither Bayer nor calibrated RGB. D6 downstream
claims must distinguish this proxy, privileged independent RGB, and future true
same-Bayer-RAW inputs. Preserve source groups, hard negatives, matched capacity,
and N1-training overlap audits before calling any task split independent.
Reconstruction is the explanatory foundation: spatial and spectral quality must
be measured seriously even though reconstruction metrics are not the ultimate
research story. Preserve an untouched final integration holdout before training.
Do not expose its truth through validation, normalization fitting or augmentation.

Run no-hardware tests in an explicit independent research environment. Commit here
before any validated Meta pin change. Never deploy this environment to acquisition.
