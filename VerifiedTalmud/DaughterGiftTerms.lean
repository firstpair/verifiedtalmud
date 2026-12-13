import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 88a:3-4. Rav and Shmuel differ over freedom of use in a gift excluding the husband.
MODEL: Keep the husband’s express exclusion fixed. Compare only personal food use against unrestricted choice.
-/
namespace Talmud.DaughterGiftTerms
open Catalog

def test (v : Person) (specific : Prop) := specific ∨ v=«shmuel-(amora)»

theorem contrast (s : Prop) :
    (test «shmuel-(amora)» s ∧ ¬test «rav» s) ↔ ¬s := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem twoGifts (a b : Prop) :
    ((test «rav» a ∧ test «rav» b) ↔ (test «shmuel-(amora)» a ∧ test «shmuel-(amora)» b)) ↔ a ∧ b := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.DaughterGiftTerms
