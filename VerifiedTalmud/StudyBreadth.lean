import VerifiedTalmud.Catalog

namespace Talmud.StudyBreadth
open Catalog

/- SOURCE: Berakhot 20a:4–5.
MODELING: Rav Pappa contrasts an earlier focus on Nezikin with teaching six orders. Test a single minimum breadth as an explanation for rain, without generalizing the anecdote. -/

def predicts (epoch : Person) (k : Nat) := k ≤ (if epoch=«rav-yehudah-b-yechezkel» then 1 else 6)

theorem monotone (k : Nat) : predicts «rav-yehudah-b-yechezkel» k → predicts «rav-pappa» k := by
  have h : «rav-pappa» ≠ «rav-yehudah-b-yechezkel» := by decide
  simp [predicts,h]; omega

theorem separate (k : Nat) : predicts «rav-pappa» k ∧ ¬predicts «rav-yehudah-b-yechezkel» k ↔ 2≤k ∧ k≤6 := by
  have h : «rav-pappa» ≠ «rav-yehudah-b-yechezkel» := by decide
  simp [predicts,h]; omega

end Talmud.StudyBreadth
