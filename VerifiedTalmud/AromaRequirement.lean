import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 46b:12-14. Rav Yehuda transmits Rav’s separate intentions for the burnt offering including aroma.
MODEL: Restrict to the reported requirements of correct designation, altar fire and aroma. Prior roasting excludes aroma. This is a model of meeting all three descriptions, not a ruling on post-fact validity.
-/
namespace Talmud.AromaRequirement
open Catalog

def test (v w : Person) (d f r p : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav» ∧ (d ∧ f ∧ r ∧ ¬p)

theorem criterion (d f r p : Prop) :
    test «rav-yehudah-b-yechezkel» «rav» d f r False ∧ ¬test «rav-yehudah-b-yechezkel» «rav» d f r p ↔ d ∧ f ∧ r ∧ p := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

theorem boundary (d f r p : Prop) (_h : ¬test «rav-yehudah-b-yechezkel» «rav» d f r p) :
    test «rav-yehudah-b-yechezkel» «rav» True True r p ↔ r ∧ ¬p := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

end Talmud.AromaRequirement
