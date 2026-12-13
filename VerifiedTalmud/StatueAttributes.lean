import VerifiedTalmud.Catalog

namespace Talmud.StatueAttributes
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 3:1:1.
MODELING: Specified denotes a rod, bird or globe in hand. Compare the sages with Shimon ben Gamliel and Meir across the listed statues. -/

def allImages (p : Person) (statue : Prop) := p=«rabbi-meir» ∧ statue

def anything (p : Person) (statue : Prop) (specified : Prop) (other : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ statue ∧ (specified ∨ other)

def sages (statue : Prop) (specified : Prop) := statue ∧ specified

theorem middlePosition (statue : Prop) (specified : Prop) (other : Prop) : (sages statue specified → anything «rabban-shimon-b-gamliel-(ii)» statue specified other) ∧ (anything «rabban-shimon-b-gamliel-(ii)» statue specified other → allImages «rabbi-meir» statue) := by
  unfold allImages anything sages at *
  grind

theorem twoGaps (statue : Prop) (specified : Prop) (other : Prop) : statue → ((allImages «rabbi-meir» statue ∧ ¬anything «rabban-shimon-b-gamliel-(ii)» statue specified other ↔ ¬specified ∧ ¬other) ∧ (anything «rabban-shimon-b-gamliel-(ii)» statue specified other ∧ ¬sages statue specified ↔ other ∧ ¬specified)) := by
  unfold allImages anything sages at *
  grind

end Talmud.StatueAttributes
