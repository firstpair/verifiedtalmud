import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 4:4:9. Rabbi Yose son of Rabbi Abun and Rabbi Ḥiyya bar Lulyani report opposite classifications for an ox. Money has the rule at the beginning and animals at the end.
MODEL: The attribution is unresolved. Vary which reporter applies the money reading rather than selecting one.
-/
namespace Talmud.OxDesignationFork
open Catalog

def test (v : Person) (yoseCash early : Prop) := ((v=«rebbi-yose-b-rebbu-abun» ∧ yoseCash) ∨ (v=«rebbi-hiyya-b-julianus» ∧ ¬yoseCash)) ↔ early

theorem criterion (c e : Prop) :
    test «rebbi-yose-b-rebbu-abun» c e ↔ ¬test «rebbi-hiyya-b-julianus» c e := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rebbi-hiyya-b-julianus»] at * <;> grind

theorem boundary (c e : Prop) :
    test «rebbi-yose-b-rebbu-abun» c e ↔ test «rebbi-hiyya-b-julianus» c (¬e) := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rebbi-hiyya-b-julianus»] at * <;> grind

end Talmud.OxDesignationFork
