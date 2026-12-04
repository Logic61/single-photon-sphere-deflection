# Arbitrarily many deflection peaks with one photon sphere

For each natural number $N$, there exists a smooth, asymptotically flat static spherical black-hole exterior in areal gauge with a simple horizon, exactly one exterior photon sphere (nondegenerate), and matter satisfying the dominant energy condition. For returning null rays with source and observer both at areal radius 10, the total azimuth swept has at least $N$ distinct strict local maxima as a function of impact parameter. A second theorem establishes the same unbounded finite multiplicity for the unwrapped scattering angle from past to future infinity. The metric may depend on $N$ and on the endpoint problem. Both Lean theorems use the spherical reduction of the Einstein equations.

Read the [formal statement](Deflection.lean), [top-level proof](Relativity.lean), [Chinese proof guide and verification instructions](README.zh.md), and [kernel replay report](verification.txt). To reproduce with Lean 4.19.0 and the pinned mathlib, run:

~~~sh
bash verify.sh
~~~

## Scattering from infinity to infinity

The theorem `Deflection.Scattering.arbitrarily_many_scattering_peaks` quantifies over the entire returning branch $R>r_{\rm ph}$. Here $U=f/r^2$, $b=1/\sqrt{U(R)}$, and the scattering angle is

$$
\alpha(b(R))=\int_R^\infty \frac{2\,dr}{r^2\sqrt{U(R)-U(r)}}-\pi.
$$

[Scattering.lean](Scattering.lean) proves integrability for every such ray, identifies the integral with the limit of the finite-endpoint expression, and proves continuity. The construction creates $N$ disjoint intervals whose interior samples exceed both endpoints even after the tails are included. [ScatteringPerturb.lean](ScatteringPerturb.lean) varies the potential by a small smooth bump supported between radii 12 and 14, where the tangential energy inequalities have strict slack. The radial pressure continues to equal the negative density. [ScatteringPeaks.lean](ScatteringPeaks.lean) proves that the angle increment from increasing the bump parameter is strictly greater for a larger turning radius within each interval. Two maximizers in the same interval can tie for only a countable exceptional set of parameters. One parameter outside their finite union gives a strict maximum in each interval, with distinct impact parameters. Peak heights need not be distinct.

## Related work and the scope of the claim

* Leite, Macedo and Crispino already demonstrated a maximum and a minimum of the scattering deflection function for a Schwarzschild black hole surrounded by a thin matter shell. Their Fig. 1 includes shells outside $3M$, where Eq. (20) gives a single light ring. Their observable uses asymptotic endpoints. [Phys. Rev. D 99, 064020 (2019), Sec. III A](https://arxiv.org/pdf/1901.07074)
* Torres et al. developed the thin-shell scattering analysis further, including the relation between geometrical optics and wave scattering. [Regge pole description of scattering by dirty black holes](https://arxiv.org/abs/2211.17147)
* Tsupko, Aratore and Perlick explicitly exhibit a nonmonotone total azimuth with the Schwarzschild photon potential in Sec. IV C, Eq. (28) and Fig. 4. Their source is at $6m$ and their observer is at infinity. One can check directly why their example fails the dominant energy condition. For the areal metric with coefficients $-A,B$, the radial null energy inequality outside the horizon requires $8\pi(\rho+p_r)=(AB)'/(rAB^2)\ge0$. At $r=500m/\pi$, their $B=1$ and $(AB)'=(m/r^2)[2-(4000/9)A]<0$. This check is our comparison with their example. [Overlapping of photon rings in black hole imaging](https://arxiv.org/html/2510.22804v3)
* Guo et al. give black holes satisfying the dominant energy condition with several photon spheres. They count extrema of the geodesic potential, whereas we count maxima of the integrated azimuth on the returning branch of one exterior photon sphere. [Black Holes with Multiple Photon Spheres](https://arxiv.org/abs/2212.12901)
* Ghosh and Debnath derive an Abel inversion for reconstructing a metric from deflection data. Applying an inverse relation to a prescribed curve would still require proving regularity, the horizon and photon-sphere properties, and the energy inequality for the reconstructed metric. [An Abel-Inversion Formalism for Spacetime Metric Reconstruction from Light Deflection](https://arxiv.org/abs/2609.16844)

A search through 2026-12-04 covering black-hole rainbow scattering, finite-distance light deflection, multiple photon spheres, inverse lensing, and the INSPIRE citation list of the 2019 thin-shell paper located no prior proof combining the dominant energy condition, a single exterior photon sphere, and unbounded finite multiplicity of strict maxima of this finite-endpoint azimuth. Priority remains open to further references. The finite-endpoint statement concerns the total azimuth itself. Adding an impact-parameter-dependent endpoint correction gives a different observable.
