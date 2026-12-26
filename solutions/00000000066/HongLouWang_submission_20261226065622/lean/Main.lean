/-
# Conjecture 00000000066: precise asymptotics of the `L^p` norm of the Dirichlet kernel

For every `1 < p < ∞`,

  `‖D_N‖_p = c_p · N^(1 - 1/p) · (1 + o(1))`  as `N → ∞`,  where
  `c_p = 2^(1 - 1/p) · ((2/π) ∫_0^∞ |sin t / t|^p dt)^(1/p)`.

* `TLMC.P00000000066.Kernel` : the Dirichlet kernel `D_N (x) = ∑_{k=-N}^{N} exp (2π i k x)`,
  its periodicity and its closed form `sin (π x) D_N (x) = sin ((2N+1) π x)`.
* `TLMC.P00000000066.Asymptotics` : the proof; the main theorem is
  `TLMC.P00000000066.main`.
-/
import TLMC.P00000000066.Kernel
import TLMC.P00000000066.Asymptotics
