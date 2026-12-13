import VerifiedTalmud.Catalog

namespace Talmud.WrittenDream
open Catalog

/- SOURCE: Bava Kamma 55a:7.
MODELING: Compare the apparent scope of Yehoshua ben Levi’s saying with its restriction to seeing the word in writing. A report of interpretation, not a prediction. -/

def broad (dream : Prop) (eulogy : Prop) := dream ∧ eulogy

def qualified (p : Person) (dream : Prop) (eulogy : Prop) (written : Prop) := p=«rabbi-yehoshua-b-levi» ∧ dream ∧ eulogy ∧ written

theorem nontextualScene (dream : Prop) (eulogy : Prop) (written : Prop) : broad dream eulogy ∧ ¬qualified «rabbi-yehoshua-b-levi» dream eulogy written ↔ dream ∧ eulogy ∧ ¬written := by
  unfold broad qualified at *
  grind

theorem whenWritingMatters (dream : Prop) (eulogy : Prop) : qualified «rabbi-yehoshua-b-levi» dream eulogy True ∧ ¬qualified «rabbi-yehoshua-b-levi» dream eulogy False ↔ broad dream eulogy := by
  unfold broad qualified at *
  grind

end Talmud.WrittenDream
