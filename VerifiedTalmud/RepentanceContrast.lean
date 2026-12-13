import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 102b:20. Rabbi Yoḥanan reports a common verse and one reading contrasting Manasseh’s repentance with the people’s failure.
MODEL: Distinguish an example ignored from general failure to repent. The alternative reading continues on the next page.
-/
namespace Talmud.RepentanceContrast
open Catalog

def test (v : Person) (king people contrast : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ¬people ∧ (contrast → king)

theorem criterion (k p : Prop) :
    test «rabbi-yochanan-b-napacha» k p False ∧ ¬test «rabbi-yochanan-b-napacha» k p True ↔ ¬p ∧ ¬k := by
  simp [test] at * <;> grind

theorem boundary (k p : Prop) :
    test «rabbi-yochanan-b-napacha» k p True ∨ test «rabbi-yochanan-b-napacha» p k True ↔ (k ↔ ¬p) := by
  simp [test] at * <;> grind

end Talmud.RepentanceContrast
