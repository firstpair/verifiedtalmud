import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 14:3:5. Rabbi Yonah’s proposed second-tithe distinction is challenged by the wine counterexample.
MODEL: Let s denote Sabbath permission and t second-tithe permission. Test two proposed transfers p and q, of permission and of prohibition respectively. The counterexample assumes the extension from heave to second tithe.
-/
namespace Talmud.SecondTitheInference
open Catalog

def test (v : Person) (s t p q : Prop) := v=«rabbi-yonah» ∧ ((p → s → t) ∧ (q → ¬s → ¬t))

theorem criterion (p q : Prop) :
    test «rabbi-yonah» True False p q ↔ ¬p := by
  simp [test] at * <;> grind

theorem boundary (s t : Prop) :
    test «rabbi-yonah» s t True True ↔ (s ↔ t) := by
  simp [test] at * <;> grind

end Talmud.SecondTitheInference
