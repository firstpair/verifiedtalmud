import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 11a:7. Rav Yehoshua son of Rav Idi answers the invitation by identifying his dream fast and Rav Hisda insists on the very day.
MODEL: Compare an ordinary deferrable fast repaid on a later day with the day-sensitive dream fast. Let d be the original day, t performance and r the undertaking of repayment.
-/
namespace Talmud.DreamFastPostponement
open Catalog

def test (v w : Person) (f r : Prop) (d t : Nat) := v=«rabbi-yehoshua-b-idi» ∧ w=«rav-chisda» ∧ (d≤t ∧ (d<t → r ∧ ¬f))

theorem criterion (r : Prop) (d t : Nat) :
    test «rabbi-yehoshua-b-idi» «rav-chisda» False r d t ∧ ¬test «rabbi-yehoshua-b-idi» «rav-chisda» True r d t ↔ d<t ∧ r := by
  simp [test,«rabbi-yehoshua-b-idi»,«rav-chisda»] at * <;> grind

theorem boundary (f r : Prop) (d t : Nat) (h : test «rabbi-yehoshua-b-idi» «rav-chisda» f r d t) :
    (test «rabbi-yehoshua-b-idi» «rav-chisda» f False d t ↔ t=d) ∧ (f → t=d) := by
  simp [test,«rabbi-yehoshua-b-idi»,«rav-chisda»] at * <;> grind

end Talmud.DreamFastPostponement
