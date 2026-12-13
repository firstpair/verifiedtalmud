import VerifiedTalmud.Catalog

namespace Talmud.PalmYield
open Catalog

/- SOURCE: Bava Batra 26a:11.
MODELING: Use Rav’s one-kav criterion tree by tree, in quarter-kav units, as a sufficient reason alone. Assume monotonicity in yield. -/

def protectedTree (p : Person) (yieldQ : Nat) := p=rav ∧ 4≤yieldQ

theorem pair (x y : Nat) (h : 7≤x+y) : protectedTree rav x ∨ protectedTree rav y := by
  unfold protectedTree at *
  grind

theorem sharp : protectedTree rav (3+3) ∧ ¬protectedTree rav 3 := by
  unfold protectedTree at *
  grind

end Talmud.PalmYield
