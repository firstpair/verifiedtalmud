import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 48a:4-7. Rav Aha son of Rava objects to Abaye that idolatrous wood introduces a further prohibition.
MODEL: Start from b unaffected charges plus one kindling charge. After substitution one ground remains with e extra prohibitions and d other entries removed. Test whether the original count is preserved.
-/
namespace Talmud.AbayeReplacementCount
open Catalog

def test (v w : Person) (b e d : Nat) := v=«rav-aha-b-rava» ∧ w=«abaye» ∧ (d≤b ∧ b-d+1+e=b+1)

theorem criterion (b e : Nat) :
    test «rav-aha-b-rava» «abaye» b e 0 ↔ e=0 := by
  simp [test,«rav-aha-b-rava»,«abaye»] at * <;> grind

theorem boundary (b e d : Nat) :
    test «rav-aha-b-rava» «abaye» b e d ↔ d=e ∧ e≤b := by
  simp [test,«rav-aha-b-rava»,«abaye»] at * <;> omega

end Talmud.AbayeReplacementCount
