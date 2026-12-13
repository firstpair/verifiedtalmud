import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 60a:4-6. Rabbi Yohanan’s defense extends Rabbi Yehuda’s blessing to repeat purchases and Rabbi Meir’s exemption likewise.
MODEL: Compare prior ownership and repeat purchase decisions under this defense. Model Rabbi Yohanan’s reconciliation as an inference rule extending the prior-ownership dispute.
-/
namespace Talmud.RepeatPurchaseBlessing
open Catalog

def test (v : Person) (o r : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (o ↔ r) ∨ v=«rabbi-yehudah-b-ilai» ∧ o ∧ r ∨ v=«rabbi-meir» ∧ ¬o ∧ ¬r

theorem criterion (o r : Prop) :
    test «rabbi-yochanan-b-napacha» o r ↔ test «rabbi-yehudah-b-ilai» o r ∨ test «rabbi-meir» o r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

theorem boundary (o r : Prop) (q : test «rabbi-yochanan-b-napacha» o r) :
    (test «rabbi-yehudah-b-ilai» o r ↔ test «rabbi-meir» (¬o) (¬r)) ∧ ¬test «rabbi-yochanan-b-napacha» o (¬r) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

end Talmud.RepeatPurchaseBlessing
