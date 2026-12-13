import VerifiedTalmud.Catalog

namespace Talmud.RefusalConsistency
open Catalog

/- SOURCE: Yevamot 108a:11–14.
MODELING: Consider ordinary marital rights, a required bill and refusal. Test Rabbi's consistency objection independently of the ensuing challenge about requiring refusal at all. -/

def eliezer (p : Person) (rights : Prop) (requiresBill : Prop) (refusal : Prop) := p=Person.eliezer ∧ ¬rights ∧ ¬requiresBill ∧ refusal

def joshua (p : Person) (rights : Prop) (requiresBill : Prop) (refusal : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ rights ∧ ¬requiresBill ∧ refusal

def criterion (p : Person) (rights : Prop) (requiresBill : Prop) := p=rabi ∧ (rights → requiresBill)

theorem selectingAReading (rights : Prop) (requiresBill : Prop) (refusal : Prop) : (eliezer Person.eliezer rights requiresBill refusal ∨ joshua «rabbi-yehoshua-b-hananyah» rights requiresBill refusal) → (criterion rabi rights requiresBill ↔ eliezer Person.eliezer rights requiresBill refusal) := by
  unfold eliezer joshua criterion at *
  grind

theorem costOfAStrongerCriterion (rights : Prop) (requiresBill : Prop) (refusal : Prop) : criterion rabi rights requiresBill → (refusal → rights) → ¬eliezer Person.eliezer rights requiresBill refusal ∧ ¬joshua «rabbi-yehoshua-b-hananyah» rights requiresBill refusal := by
  unfold eliezer joshua criterion at *
  grind

end Talmud.RefusalConsistency
