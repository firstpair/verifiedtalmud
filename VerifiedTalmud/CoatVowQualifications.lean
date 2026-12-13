import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:8:7. A qualification reported in Rabbi Yirmeya’s name concerns absence of a tallit and Rabbi Yose ben Abun mentions light vows.
MODEL: Compare scope restrictions separately on the use of a coat during release. Interpret absence as the relevant local condition. Do not silently decide whether these restrictions are cumulative.
-/
namespace Talmud.CoatVowQualifications
open Catalog

def test (v : Person) (t l : Prop) := (v=«rabbi-yirmeyah» ∧ ¬t) ∨ (v=«rebbi-yose-b-rebbu-abun» ∧ l)

theorem criterion (t l : Prop) :
    (test «rabbi-yirmeyah» t l ↔ test «rebbi-yose-b-rebbu-abun» t l) ↔ (t ↔ ¬l) := by
  simp [test,«rabbi-yirmeyah»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

theorem boundary (t l : Prop) :
    (test «rabbi-yirmeyah» t l ∨ test «rebbi-yose-b-rebbu-abun» t l) ∧ ¬(test «rabbi-yirmeyah» t l ∧ test «rebbi-yose-b-rebbu-abun» t l) ↔ (t ↔ l) := by
  simp [test,«rabbi-yirmeyah»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

end Talmud.CoatVowQualifications
