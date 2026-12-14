import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 136a:2. The singular and plural formulations of tithes are reconciled by distinguishing types of partnership.
MODEL: Count participants in the two classes. Assume a positive Israelite share and model only the discussed ownership condition.
-/
namespace Talmud.TithePartnershipLimits
open Catalog

def test (j g : Nat) := 0<j ∧ g=0

theorem criterion (j g x y : Nat) :
    test (j+x) (g+y) ↔ (test j g ∧ y=0) ∨ (test x y ∧ g=0) := by
  simp [test] at * <;> grind

theorem boundary (j g : Nat) (h : test j g) :
    (j+g≠1 ↔ 2≤j) ∧ ¬test j (g+1) := by
  simp [test] at * <;> grind

end Talmud.TithePartnershipLimits
