import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 30b:5-7. Rav Nahman bar Yitzhak explains Rabbi Shimon through a fallen sukkah whose instability was known beforehand.
MODEL: Track the two objections separately. Actual collapse removes dismantling, prior anticipation answers the preparedness objection. Compare the initial reply and its refinement.
-/
namespace Talmud.FallenSukkaAnticipation
open Catalog

def test (v w : Person) (r c a : Prop) := v=«rav-nahman-b-yitzhak» ∧ w=«shimon-bar-yochai» ∧ (c ∧ (r → a))

theorem criterion (c a : Prop) :
    test «rav-nahman-b-yitzhak» «shimon-bar-yochai» False c a ∧ ¬test «rav-nahman-b-yitzhak» «shimon-bar-yochai» True c a ↔ c ∧ ¬a := by
  simp [test,«rav-nahman-b-yitzhak»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (r a : Prop) :
    test «rav-nahman-b-yitzhak» «shimon-bar-yochai» r True a ∧ ¬test «rav-nahman-b-yitzhak» «shimon-bar-yochai» r False a ↔ ¬r ∨ a := by
  simp [test,«rav-nahman-b-yitzhak»,«shimon-bar-yochai»] at * <;> grind

end Talmud.FallenSukkaAnticipation
