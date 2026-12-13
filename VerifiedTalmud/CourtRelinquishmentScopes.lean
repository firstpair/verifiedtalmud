import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 75b:5-7. Shmuel and Rabbi Yohanan each explain why adjacent courtyards need not inherit the nested case.
MODEL: Compare their proposed reconciliations. In Shmuel’s defense mutual obstruction supports relinquishment, in Rabbi Yohanan’s defense a resident can reject an obstructing arrangement. m and d stand for those two obstacles, not competing rulings in every case.
-/
namespace Talmud.CourtRelinquishmentScopes
open Catalog

def test (v : Person) (m d : Prop) := (v=«shmuel-(amora)» ∧ m) ∨ (v=«rabbi-yochanan-b-napacha» ∧ ¬d)

theorem criterion (m d : Prop) :
    (test «shmuel-(amora)» m d ↔ test «rabbi-yochanan-b-napacha» m d) ↔ (m ↔ ¬d) := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (m d : Prop) :
    test «rabbi-yochanan-b-napacha» m d ∧ ¬test «shmuel-(amora)» m d ↔ ¬m ∧ ¬d := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.CourtRelinquishmentScopes
