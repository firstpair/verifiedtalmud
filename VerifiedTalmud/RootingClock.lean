import VerifiedTalmud.Catalog

namespace Talmud.RootingClock
open Catalog

/- SOURCE: Rosh Hashanah 13b:3–5.
MODELING: For the listed crops model Rabba’s explanation with rooting times and staggered picking across a single New Year boundary. Assume picking follows rooting. Distinguish rooting from the vegetable test. -/

def outgoing (p : Person) (root picked boundary : Nat) :=
 (p=«rabbah-b-nachmani» ∧ root<boundary) ∨ (p≠«rabbah-b-nachmani» ∧ picked<boundary)

theorem shared (r a b n : Nat) (h : r≤a) (k : a<n) (j : n≤b) : outgoing «rabbah-b-nachmani» r a n ∧ outgoing «rabbah-b-nachmani» r b n ∧ ¬b<n := by
  unfold outgoing at *
  grind

theorem span (r t n : Nat) (h : r≤t) : ¬(outgoing «rabbah-b-nachmani» r t n ↔ t<n) ↔ r<n ∧ n≤t := by
  unfold outgoing at *
  grind

end Talmud.RootingClock
