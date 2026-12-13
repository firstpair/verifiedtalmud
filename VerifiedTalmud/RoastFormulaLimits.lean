import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 7:1:9. Rabbi Yose ben Abun reports Rav’s contrast between buying meat for Passover for oneself and buying for the speaker to roast.
MODEL: Let p denote the Passover formula and r purchase for the speaker. The examples vary in both purpose and beneficiary. Compare two classifiers that fit those examples, without ruling on the unquoted crossed cases.
-/
namespace Talmud.RoastFormulaLimits
open Catalog

def test (v w : Person) (u p r : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ w=«rav» ∧ ((u ∧ ¬p) ∨ (¬u ∧ r))

theorem criterion (p r : Prop) :
    (test «rebbi-yose-b-rebbu-abun» «rav» True p r ↔ test «rebbi-yose-b-rebbu-abun» «rav» False p r) ↔ (p ↔ ¬r) := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rav»] at * <;> grind

theorem boundary (p r : Prop) :
    (test «rebbi-yose-b-rebbu-abun» «rav» True p r ∧ ¬test «rebbi-yose-b-rebbu-abun» «rav» False p r) ∨ (test «rebbi-yose-b-rebbu-abun» «rav» False p r ∧ ¬test «rebbi-yose-b-rebbu-abun» «rav» True p r) ↔ (p ↔ r) := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rav»] at * <;> grind

end Talmud.RoastFormulaLimits
