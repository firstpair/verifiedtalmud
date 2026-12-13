import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 35a:1-3. Witnessed destruction is replaced with witnessed theft. Knowledge of visitors distinguishes creditor from debtor.
MODEL: A possible recovery is modeled as survival together with access to a lead. It is not a guarantee of finding the item.
-/
namespace Talmud.CollateralRecovery
open Catalog

def possible (v : Person) (lead : Prop) :=
  v=«rav-yosef-b-chiyya» ∧ lead

theorem change (l : Prop) :
    (possible «rav-yosef-b-chiyya» l ∧ ¬possible «rava» l) ↔ l := by
  simp [possible,«rav-yosef-b-chiyya»,«rava»]

theorem asymmetry (c b : Prop) :
    (possible «rav-yosef-b-chiyya» c ∧ ¬possible «rav-yosef-b-chiyya» b) ↔ c ∧ ¬b := by
  simp [possible]

end Talmud.CollateralRecovery
