import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 3:5:4. The opening attributions distinguish whether worship of another’s object disqualifies it.
MODEL: Compare the broad and ownership-limited versions before the alternative higher-use reading. Do not supplement the Hebrew with Meir.
-/
namespace Talmud.WorshipOwnershipReports
open Catalog

def test (v : Person) (a o : Prop) := a ∧ (v=«rabbi-yehudah-b-ilai» ∨ v=«rabbi-yose-b-chalafta» ∧ o)

theorem criterion (a o : Prop) :
    test «rabbi-yehudah-b-ilai» a o ∧ ¬test «rabbi-yose-b-chalafta» a o ↔ a ∧ ¬o := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (a o p : Prop) :
    test «rabbi-yose-b-chalafta» a (o ∨ p) ↔ test «rabbi-yose-b-chalafta» a o ∨ test «rabbi-yose-b-chalafta» a p := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.WorshipOwnershipReports
