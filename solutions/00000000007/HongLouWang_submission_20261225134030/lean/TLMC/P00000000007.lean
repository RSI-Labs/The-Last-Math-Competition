/-
Umbrella module for the proof of conjecture 00000000007.  Every module of the proof is
imported here.

* `Basic`:        digit representations, `lpow`, loop pumping for Mathlib's `DFA`,
                  the predicate `IsAutomatic`;
* `Pumping`:      closed form of the values of pumped words, the main theorem;
* `Corollaries`:  reformulations of the main theorem (real / integer coefficients);
* `Examples`:     the base-`k` repunits are a sparse `k`-automatic set.
-/
import TLMC.P00000000007.Basic
import TLMC.P00000000007.Pumping
import TLMC.P00000000007.Corollaries
import TLMC.P00000000007.Examples
