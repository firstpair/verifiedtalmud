import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 9:1:3. Rabbi Yose son of Abun’s report in Rav’s name prompts a reversal of the two brothers’ descriptions.
MODEL: Follow the bracketed Hebrew correction, not the repeated English order. Model the qualifying direction of the proposed example, with true denoting a qualified priest.
-/
namespace Talmud.PriestRolesEmendation
open Catalog

def test (v w : Person) (h l : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ w=«rav» ∧ (¬h ∧ l)

theorem criterion (h l : Prop) :
    test «rebbi-yose-b-rebbu-abun» «rav» h l ∨ test «rebbi-yose-b-rebbu-abun» «rav» l h ↔ (h ↔ ¬l) := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rav»] at * <;> grind

theorem boundary (h l : Prop) (q : test «rebbi-yose-b-rebbu-abun» «rav» h l) :
    ¬test «rebbi-yose-b-rebbu-abun» «rav» l h ∧ ¬test «rebbi-yose-b-rebbu-abun» «rav» h h ∧ ¬test «rebbi-yose-b-rebbu-abun» «rav» l l := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rav»] at * <;> grind

end Talmud.PriestRolesEmendation
