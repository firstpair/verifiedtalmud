import VerifiedTalmud.Catalog

namespace Talmud.EightyLoavesIntent
open Catalog

/- SOURCE: Kiddushin 51a:5–7.
MODELING: Use Rabbi Yehoshua ben Levi's distinction between explicit selection, the all-eighty condition, and silence. Compare Hezekiah's reserve interpretation with Rabbi Yohanan's large-offering interpretation. -/

def reserve (count : Nat) (allOrNothing : Prop) := (allOrNothing ∧ count=0) ∨ (¬allOrNothing ∧ count=40)

def large (p : Person) (count : Nat) (specifyForty : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((specifyForty ∧ count=40) ∨ (¬specifyForty ∧ count=0))

theorem explicitAgreement (count : Nat) (specifyForty : Prop) (allOrNothing : Prop) : ¬(specifyForty ↔ allOrNothing) → (reserve count allOrNothing ↔ large «rabbi-yochanan-b-napacha» count specifyForty) := by
  unfold reserve large at *
  grind

theorem unspecifiedOutcome (count : Nat) (specifyForty : Prop) (allOrNothing : Prop) : ¬specifyForty → ¬allOrNothing → (reserve count allOrNothing ↔ count=40) ∧ (large «rabbi-yochanan-b-napacha» count specifyForty ↔ count=0) ∧ ¬(reserve count allOrNothing ∧ large «rabbi-yochanan-b-napacha» count specifyForty) := by
  unfold reserve large at *
  grind

end Talmud.EightyLoavesIntent
