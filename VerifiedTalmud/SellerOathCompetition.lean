import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 96b:18-20. Rabbi Meir requires the seller’s oath when both claim the birth in their possession.
MODEL: Restrict to the competing assertions or a silent opponent. Compare the sages’ exemption for a slave with the oath on a disputed calf using a flag for adopting their exemption.
-/
namespace Talmud.SellerOathCompetition
open Catalog

def test (v : Person) (a b s r : Prop) := v=«rabbi-meir» ∧ (a ∧ b ∧ ¬(s ∧ r))

theorem criterion (a b s : Prop) :
    test «rabbi-meir» a b s False ∧ ¬test «rabbi-meir» a b s True ↔ a ∧ b ∧ s := by
  simp [test] at * <;> grind

theorem boundary (a b s : Prop) (h : test «rabbi-meir» a b s False) :
    ¬test «rabbi-meir» (¬a) b s False ∧ ¬test «rabbi-meir» a (¬b) s False ∧ test «rabbi-meir» a b (¬s) False := by
  simp [test] at * <;> grind

end Talmud.SellerOathCompetition
