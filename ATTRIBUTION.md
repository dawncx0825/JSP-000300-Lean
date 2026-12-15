# Sources and ownership

The mathematical proof is OpenAI's [The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026), dated 14 December 2026, family 385. The step-one inputs in certificates, including verify_table.py, are unmodified upstream files under the repository's Apache 2.0 license. The project does not claim mathematical priority or authorship of those files.

The definitions in JSP300/Basic.lean reproduce Nat.Full and Nat.Powerful from the Formal Conjectures Authors (2025, Apache 2.0), [Full.lean](https://github.com/google-deepmind/formal-conjectures/blob/44b2fec0f6569f6c28d3f21218df1d903f960496/FormalConjecturesForMathlib/Data/Nat/Full.lean). Only the definitions and license header are extracted. The target is the [main statement](https://github.com/google-deepmind/formal-conjectures/blob/44b2fec0f6569f6c28d3f21218df1d903f960496/FormalConjectures/ErdosProblems/364.lean). The original imports FormalConjecturesUtil. The proof project imports mathlib directly, with no conjecture module or placeholder.

GitHub account [dawncx0825](https://github.com/dawncx0825) directed this formalization. OpenAI Codex developed the local Lean proofs, verification code, run-length cone verifier and generators, including the finite enumeration and its integration with the analytic estimates. JSP300/Interval.lean adapts the log step, Euler constant and log(2π) bounds from [OpenAI's BridgeStability.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/BridgeStability.lean#L20-L55) under Apache 2.0, with a harmonic cutoff at 64 and a strengthened estimate. The remaining interval calculation uses the progression paper's quadratic-base formula. The primality criterion is mathlib's lucas_primality. The relative proof imports the pinned Beal modules. Existing JSP621, JSP773 and JSP780 work informed the engineering approach. The pinned mathlib, LeanSearchClient, Qq, aesop, batteries, importGraph, plausible and ProofWidgets repositories use Apache 2.0. Cli uses MIT. See lake-manifest.json for dependency revisions. The pinned OpenAI dependency closure and license are in vendor/. The local record does not assert independent human review.

The two error conditions in [Jet.lean](JSP300/Jet.lean) follow [OpenAI's Jets.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Jets.lean) under Apache 2.0. Here the embedding is an arbitrary isometric field map. The scaled polynomial argument, the complementary-root estimate, the arithmetic sieve and the kernel computations in this project are local developments. The first relative checks used a local build of OpenAI's Beal sources. Their status is recorded separately from the main Lake target.

The separate relative modules named Cal* and Spec* are ports of modules
from OAI/NumberTheory/Beal/Calibration and SpectralBound in OpenAI math
d8a83e95f2784780115951f4e26343f0de305676, under Apache 2.0.
File headers identify the source modules. Changes include the integral
quadratic flag coefficients, the restriction of slots to the subgroup over
the base field, embedding-dependent duals, the quadratic discriminant
correction and prime sums selected by the old slot's automorphism.
The absolute sweep, packet and window constructions are upstream work.


The 736 unmodified upstream modules are listed with Git blob IDs and SHA-256 digests in [the dependency record](logs/upstream-deps.tsv). Each was compared against the git tree for the pinned OpenAI commit. The accompanying [license](vendor/LICENSE) applies to those files. Local adaptations in relative/ retain separate filenames. The Neutral* and Relative* proofs use the neutral exchange and jet constructions from Beal, with source identifications in the affected modules. The archimedean estimate in SharpConstant uses the same logarithm bounds as Interval.

RelativePrime, PrimeLaplace, PrimeRight, PrimePositivity, PrimeStrip, PrimeInversion, PrimeContour, PrimeDesmooth, PrimeTheta, PrimeAsymptotic and PrimeMertens adapt Beal/PrimeEstimate under Apache 2.0. Their headers identify the individual sources. PrimeCharacter, PrimeBridge and PrimePsi develop the arithmetic of the twist used here. UniformSpectral adapts SpectralBound/Inequality. The specialization uses an unscaled graph, a relative indexing set, and the two prime classes for the discriminant 12.
