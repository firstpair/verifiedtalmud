import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 125a:3. Abaye restricts Rav’s prohibition to cloth lacking three by three fingerbreadths.
MODEL: Model a rectangular fragment with whole sides, assessing the cited lack of size rather than all possible uses.
-/
namespace Talmud.CloakFragmentDimensions
open Catalog

def test (v : Person) (teacher : Person) (width length : Nat) := v=«abaye» ∧ teacher=«rav» ∧ (width<3 ∨ length<3)

theorem criterion (w l k : Nat) :
    ¬test «abaye» «rav» (w+k) (l+k) ↔ 3-min w l≤k := by
  simp [test,«abaye»,«rav»] at * <;> grind

theorem boundary (w l : Nat) :
    test «abaye» «rav» w l ∧ ¬test «abaye» «rav» (w+1) l ↔ w=2 ∧ 3≤l := by
  simp [test,«abaye»,«rav»] at * <;> grind

end Talmud.CloakFragmentDimensions
