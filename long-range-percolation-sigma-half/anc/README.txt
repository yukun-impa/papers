Improved bounds on the threshold of one-dimensional long-range percolation
at sigma = 1/2, by Yukun Zhao

Run the commands below from the anc directory. The two primary checks use
Python 3.10+ with no third-party modules. The upper check invokes g++ with
-std=c++17 and requires unsigned __int128. No network access is needed.
Each primary check prints PASS on success and exits nonzero on failure.

1. Upper bound at C = 0.3932 (Theorem 1, Sections 2 to 4)

  python3 -I -B incoming/verify.py

The Python driver checks the SHA-256 digest of incoming/b13.json, compiles
incoming/kernel.cpp in a temporary directory, and generates all inputs to
the two integer kernels. The digest is
  a858691f3d968217a328838cf2c717d42b293c6727c25341bd61b82b64bcc188

The certificate contains four arrays in increasing nonempty mask order.
Bit j represents site j. Section 4.1 defines the component weights from the
base, short_weights and long_weights arrays. The vector array gives a
positive test vector. The verifier checks the mixed moment lower bound
and computes separate bridge contributions for steps of length 1 and
steps of length at least 2. All displayed upper bounds round upward.

Expected output includes

  partitions 27644437 mass error at most 0.000000000009
  m12 >= 1.099892814598
  m11, m12, m22 upper bounds 1.092155721038 1.099892814618 1.116118020345
  weighted return upper bound 0.436239369752
  reset upper bound 0.044098509505
  rows 8191 worst mask 8191 eta <= 0.999878496843
  PASS C_c <= 0.3932

2. Lower bound at C = 0.229026 (Theorem 2, Section 5)

  python3 -I -B verify_geodesic_16.py

This program builds the states and the test vector from scratch. It uses
caps (32, 10, 5, 2), an extra vertex within distance 16, and a reset for
longer jumps than 32. The term count includes one reset per row and counts
signed jumps separately before combining equal destinations.

Expected output includes

  matrix 299549 rows 18106309 terms 26317 suffixes
  step 12 at C = 229/1000 ratio at most 999884231742 / 1000000000000
  PASS C_c >= 0.229026, exact ratio upper bound 57249871514735823/57250000000000000

The first ratio is at H = 0.229. Section 5 bounds the transfer at the target
by multiplying this ratio by 229026/229000 before comparing with one.

3. Optional lower-bound cross-checks

These commands need NumPy, SciPy and mpmath. The direct check can use
about 8 GB of memory. Both programs default to radius 16.

  python3 -B certify_geodesic.py 229026/1000000 16

This version builds a vector by numerical iteration and checks every row
in integer arithmetic directly at the target on a 2^-62 grid. The tested
run gave 299549 states and an upper bound of 0.999992181643 (PASS).
The proposed vector may vary slightly across numerical libraries.

  python3 -B recheck_geodesic.py 0.229026 16

Floating-point comparison only. After combining equal destinations, the
matrix has 17951308 nonzero entries and spectral radius about 0.999991055172.
To reproduce the earlier radius-12 bound, use

  python3 -B certify_geodesic.py 22862/100000 12

4. Single-table comparison certificates (Section 4.4, Table 1)

Run each command from anc. The first three use Python. The 11-site
checker also needs a C compiler and reads its compressed input directly.

  python3 -I -B exact-verifier/reweighted_selection.py verify reweighted-selection-b8-04230.json
  python3 -I -B exact-verifier/reweighted_selection.py verify reweighted-selection-b9-04158.json
  python3 -I -B exact-verifier/reweighted_selection.py verify reweighted-selection-b10-04101.json
  (cd exact-verifier/checker && python3 -E -s -B check.py ../../reweighted-selection-b11-0404961.json.xz)

Expected rigorous upper bounds on the maximum row ratio

  b     C          ratio at most
  8     0.4230     0.999889850312
  9     0.4158     0.999919302228
  10    0.4101     0.999609688740
  11    0.404961   0.999989967031

The SHA-256 digest of the uncompressed 11-site input is
  7c48cb952719bf97e7924419b72e5cca1458204488ee3a7f580122dc7f6bf435

For the numerical comparison in the last column, use NumPy and mpmath.
For example, the following gives approximately 0.999987403.

  python3 -B recheck_reweighted.py reweighted-selection-b11-0404961.json.xz 1024

This numerical comparison uses the single-table formula. Use the primary
checker in part 1 for the two-table certificate. A failed contraction test
only means that the given sufficient condition did not certify the bound.
