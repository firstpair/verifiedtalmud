import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 38b:5. Abaye distinguishes a denial of wheat from a denial of the entire grain deposit.
MODEL: Record actual quantities in reportable units. Test for a false denial alone, setting other liability requirements aside.
-/
namespace Talmud.GrainDenialBreadth
open Catalog

def test (v : Person) (g : Prop) (x b s : Nat) := v=«abaye» ∧ (0<x ∨ g ∧ 0<b+s)

theorem criterion (x b s : Nat) :
    test «abaye» True x b s ∧ ¬test «abaye» False x b s ↔ x=0 ∧ 0<b+s := by
  simp [test] at * <;> grind

theorem boundary (x b s : Nat) (h : test «abaye» True x b s) (q : ¬test «abaye» False x b s) :
    test «abaye» True 0 (b+s) 0 ∧ (test «abaye» True 0 b 0 ∨ test «abaye» True 0 0 s) := by
  simp [test] at * <;> grind

end Talmud.GrainDenialBreadth
