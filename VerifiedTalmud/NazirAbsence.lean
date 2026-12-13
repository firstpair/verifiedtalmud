import VerifiedTalmud.Catalog

namespace Talmud.NazirAbsence
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 9:1:7.
MODELING: Compare the readings of the unqualified direction to drink with both explicit alternatives in the discussion. Use none for silence on absence and some for an explicit answer. These are the permissions attributed in the reported historical case. -/

def mayDrink (p : Person) (present : Prop) (absentClause : Option Bool) :=
  present ∨ absentClause=some true ∨ (absentClause=none ∧ p=«rabbi-yose-b-chalafta»)

theorem gap (here : Prop) (c : Option Bool) : (mayDrink «rabbi-yose-b-chalafta» here c ∧ ¬mayDrink «rabbi-meir» here c) ↔ ¬here ∧ c=none := by
  have h : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold mayDrink; grind

theorem both (c : Option Bool) : (mayDrink «rabbi-yose-b-chalafta» False c ∧ mayDrink «rabbi-meir» False c) ↔ c=some true := by
  have h : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold mayDrink; grind

theorem recover (a b : Option Bool) : ((mayDrink «rabbi-meir» False a ↔ mayDrink «rabbi-meir» False b) ∧ (mayDrink «rabbi-yose-b-chalafta» False a ↔ mayDrink «rabbi-yose-b-chalafta» False b)) → a=b := by
  unfold mayDrink
  have h : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  cases a <;> cases b <;> simp [h] <;> intros <;> grind

end Talmud.NazirAbsence
