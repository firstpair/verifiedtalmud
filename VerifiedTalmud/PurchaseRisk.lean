import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 81b:4-8. The ordinary-day clause challenges Rav Huna’s pulling explanation. Rabbi Shmuel bar Yitzḥak proposes acquisition by a third party.
MODEL: Compare the hypotheses for an absent buyer, treating special dates as beneficial. Buyer risk stands for effective acquisition.
-/
namespace Talmud.PurchaseRisk
open Catalog

def test (v : Person) (special : Prop) := v=«rav-huna» ∨ special

theorem diagnosis (s : Prop) :
    (test «rav-huna» s ∧ ¬test «rabbi-shmuel-b-yitzhak» s) ↔ ¬s := by
  simp [test,«rav-huna»,«rabbi-shmuel-b-yitzhak»] at * <;> grind

theorem contrast (a b : Prop) :
    (test «rabbi-shmuel-b-yitzhak» a ∧ ¬test «rabbi-shmuel-b-yitzhak» b ∧ (test «rav-huna» a ↔ test «rav-huna» b)) ↔ a ∧ ¬b := by
  simp [test,«rav-huna»,«rabbi-shmuel-b-yitzhak»] at * <;> grind

end Talmud.PurchaseRisk
