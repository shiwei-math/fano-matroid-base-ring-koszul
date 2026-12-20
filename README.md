# The Fano matroid base ring is Koszul over every field

[Read the paper](main.pdf) | [LaTeX source](main.tex) | [Exact finite checks](verify_certificates.py) | [Citation](CITATION.cff) | [Zenodo DOI 10.5281/zenodo.25460836](https://doi.org/10.5281/zenodo.25460836)

Shiwei Chen | Nanjing Tech University, Nanjing 211816, China

[zabc@njtech.edu.cn](mailto:zabc@njtech.edu.cn) | [ORCID 0009-0001-2523-700X](https://orcid.org/0009-0001-2523-700X)

December 21, 2026 | Version 1.0.0

## Main result

For every field $k$, the standard graded base rings $k[F_7]$ and
$k[F_7^*]$ are Koszul. Each basis monomial has degree one. Theorem 1
answers [Backman et al., Open Problem 6.2](https://arxiv.org/pdf/2606.13960#page=12)
and, with the [known small cases](https://arxiv.org/abs/2001.11835),
completes the result for matroids with at most seven elements.
The [matroid 2-sum theorem](https://doi.org/10.5281/zenodo.25455850)
then gives the corresponding statement for iterated 2-sums.

The original Fano toric ideal has no quadratic Groebner basis in its
basis variables, as proved by [Backman et al.](https://arxiv.org/abs/2606.13960)
and [De Loera et al.](https://arxiv.org/abs/2606.11014).
Sections 2-5 split the 28 bases along $x_1+x_2=1$ into two sets
of 20 and 24 bases sharing 16. The first ring has a Koszul filtration.
On the second, two integer lifts give projection kernels with linear
resolutions. One quotient in the lower step obtains its linear
resolution from the upper step. An exact Hilbert series identity at
each projection establishes the colons in all degrees.

## Additional results and obstructions

- Section 6 excludes variable-deletion filtrations and proper regular
  flag subdivisions with Koszul Ehrhart rings on the 24-letter side.
- Sections 7-8 prove a criterion for intersections of face ideals,
  preservation under stressed-subset relaxation in every rank, and
  quadratic Groebner bases for Pappus and non-Pappus.
- Section 9 proves that exactly three nonredundant heights are needed
  on the unsplit Fano configuration under the pair-interval and
  quadratic-presentation hypotheses. Two kernels in the example have
  nonlinear first syzygies.
- Section 10 excludes a specified class of binary splitting trees for
  matroids with an $AG(3,2)$ minor. This leaves Koszulness of the cube
  undecided. Section 11 explains why two failed orders also leave
  Open Problems 6.3 and 6.4 undecided.

Open Problem 6.1 (Koszulness of arbitrary matroid base rings) and
quadratic generation of $I_M$ in general rank remain open.

## Reproduce the finite checks

Run from this directory with Python 3.11 or later. The verifier uses
only the standard library. Keep all six data files beside the script.
Verification is offline and requires no SAT solver.

```sh
python -B verify_certificates.py
```

The ordinary run prints its summaries after all assertions pass. The
other three invocations below are deliberate failure tests.

| Command | Exit | Expected result |
| --- | ---: | --- |
| `python -B verify_certificates.py` | 0 | All certificates pass |
| `python -O verify_certificates.py` | 1 | The assertion guard stops execution |
| `python -B verify_certificates.py --mutate` | 1 | Removing an endpoint leaves the set `{7, 22}` without a unit move |
| `python -B verify_certificates.py --unknown-flag` | 2 | The argument parser rejects the flag |

| Data file | What the verifier checks |
| --- | --- |
| [fano_data.json](fano_data.json) | 192 nonempty filtration masks, 8,636 minimal colon tests, 392,056 covering tests, 69 minimal hitting sets, 14 cost orders and both Hilbert identities |
| [chart24.rup](chart24.rup) | Five bar homology obstructions and 2,444 reverse unit propagation steps on a reconstructed formula with 1,613 variables and 16,714 clauses |
| [ceiling.json](ceiling.json) | 547 normalized first heights, 80 two-height systems and 84 refutations with 13,622 input clauses and 9,699 deductions |
| [three.json](three.json) | 1,081 maximal cliques at the top, the three quadratic projection kernels and two degree-four syzygy witnesses |
| [frontier.json](frontier.json) | Eight quadratic orders, including the two nine-point cases |
| [controls.json](controls.json) | Two failed orders with 2 and 15 excess normal cubics |

The verifier also checks the projected multidegrees through degree
five, 28 possible first cuts on the affine cube and 374 ground-pair
lifts on thirteen configurations. The finite checks certify the
specified computations. The manuscript proves the reductions from
arbitrary degree to those computations.

The five eight-element comparison orders are relabelled from the
[Backman et al. witness archive](https://github.com/gaku-liu/quadratic_triangulations/blob/main/witnesses_8elt_matroids.zip).
Section 11 gives the correspondence. The labels follow the
[SageMath matroid database](https://github.com/sagemath/sage/blob/develop/src/sage/matroids/database_matroids.py).

## Build and integrity

Run `tectonic main.tex` to rebuild the paper. The source is also
compatible with pdfLaTeX. Run `pdflatex main.tex` until references
stabilize. The bibliography is included in the source.

To check the distributed files before rebuilding the PDF, run
`sha256sum -c SHA256SUMS.txt` with a compatible SHA-256 utility.
[SHA256SUMS.txt](SHA256SUMS.txt) covers every tracked file except
itself. A local PDF rebuild can change metadata.

The [MIT license](LICENSE) accompanies this release.
