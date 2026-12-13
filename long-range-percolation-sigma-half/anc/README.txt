Ancillary files for "Improved bounds on the threshold of one-dimensional
long-range percolation at sigma = 1/2" (Yukun Zhao).

Certificates (Section 4):
  reweighted-selection-b8-04230.json        C = 0.4230,   b = 8
  reweighted-selection-b10-04101.json       C = 0.4101,   b = 10
  reweighted-selection-b11-0404961.json.xz  C = 0.404961, b = 11
  (uncompressed SHA-256 7c48cb952719bf97e7924419b72e5cca1458204488ee3a7f580122dc7f6bf435)

Exact verification (Python 3, a C compiler for the b = 11 kernel):
  cd exact-verifier/checker
  python3 -E -s -B check.py ../../reweighted-selection-b11-0404961.json.xz
    -> RESULT valid=true score=0.404961 ... contraction ratio <= 0.999989967031
       (about 3 minutes on 4 cores)
  python3 -I exact-verifier/reweighted_selection.py verify reweighted-selection-b8-04230.json
    -> RESULT valid=true score=0.4230 ... contraction ratio <= 0.999889850312
  python3 -I exact-verifier/reweighted_selection.py verify reweighted-selection-b10-04101.json
    -> RESULT valid=true score=0.4101 ... contraction ratio <= 0.999609688740 (about 9 minutes)

Independent floating-point check (numpy, mpmath), written from Theorem 4 only:
  python3 recheck_reweighted.py reweighted-selection-b11-0404961.json.xz 1024
    -> eta = 0.999987403...   (b = 8: 0.999887490, b = 10: 0.999607064)

Lower bound, Theorem 2 (Section 5; Python 3 with numpy and scipy):
  python3 recheck_geodesic.py 0.22862 12
    -> 161109 reflection classes, 9453423 entries, spectral radius 0.99987980...
  python3 certify_geodesic.py 22862/100000 12
    -> PASS, every row ratio <= 0.999880920777   (about 1 minute)
  Controls: certify_geodesic.py 2287/10000 12 fails (1.000216...);
            radius 0 at 2263/10000 passes (26317 classes, <= 0.999753316124).
