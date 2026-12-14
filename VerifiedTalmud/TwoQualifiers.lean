import VerifiedTalmud.Catalog

namespace Talmud.TwoQualifiers
open Catalog

/- SOURCE: Niddah 29a:8–9.
MODELING: Compare the original disjunction with Yohanan’s proposed conjunctive reading. Test whether the majority clause applies, not independent status. -/

def broad (divided : Prop) (reversed : Prop) := divided ∨ reversed

def joint (p : Person) (divided : Prop) (reversed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ divided ∧ reversed

theorem scopeRemoved (divided : Prop) (reversed : Prop) : broad divided reversed ∧ ¬joint «rabbi-yochanan-b-napacha» divided reversed ↔ ¬(divided ↔ reversed) := by
  unfold broad joint at *
  grind

theorem reasonForEmendation (divided : Prop) (reversed : Prop) : ¬reversed → (broad divided reversed ↔ divided) ∧ ¬joint «rabbi-yochanan-b-napacha» divided reversed := by
  unfold broad joint at *
  grind

end Talmud.TwoQualifiers
