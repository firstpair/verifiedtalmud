import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 5a:12. Rabbi Ḥiyya’s two nephews are both sons of brothers, but only Rav also qualifies through a sister.
MODEL: Model just the two named relatives and the first kinship explanation, allowing multiple valid labels.
-/
namespace Talmud.NephewLabels
open Catalog

def test (v : Person) (nephew : Person) (sister : Prop) := v=«rabbi-chiyya» ∧ (nephew=«rav» ∨ (nephew=«rabbah-b-hanah» ∧ ¬sister))

theorem identify (s : Prop) :
    (test «rabbi-chiyya» «rav» s ∧ ¬test «rabbi-chiyya» «rabbah-b-hanah» s) ↔ s := by
  simp [test,«rabbi-chiyya»,«rav»,«rabbah-b-hanah»] at * <;> grind

theorem both  (n : Person) :
    (test «rabbi-chiyya» n True ∧ test «rabbi-chiyya» n False) ↔ n=«rav» := by
  simp [test,«rabbi-chiyya»,«rav»,«rabbah-b-hanah»] at * <;> grind

end Talmud.NephewLabels
