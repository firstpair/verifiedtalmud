import VerifiedTalmud.Catalog

namespace Talmud.ClearUndertaking
open Catalog

/- SOURCE: Chagigah 10a:10.
MODELING: Tarfon as transmitted by Yehuda requires clarity at declaration. Test the complementary predictions described in the English illustration, with correctness and initial clarity as necessary conditions for each vow. -/

def firstGate (p : Person) (correct : Prop) (clearOne : Prop) := p=«rabbi-tarfon» ∧ correct ∧ clearOne

def secondGate (p : Person) (correct : Prop) (clearTwo : Prop) := p=«rabbi-tarfon» ∧ ¬correct ∧ clearTwo

theorem exclusiveCandidates (correct : Prop) (clearOne : Prop) (clearTwo : Prop) : ¬(firstGate «rabbi-tarfon» correct clearOne ∧ secondGate «rabbi-tarfon» correct clearTwo) := by
  unfold firstGate secondGate at *
  grind

theorem retrospectiveKnowledge (clearOne : Prop) (clearTwo : Prop) : (∀ outcome : Prop, ¬firstGate «rabbi-tarfon» outcome clearOne ∧ ¬secondGate «rabbi-tarfon» outcome clearTwo) ↔ ¬clearOne ∧ ¬clearTwo := by
  unfold firstGate secondGate
  constructor
  · intro h
    have h₁ := h True
    have h₂ := h False
    grind
  · grind

end Talmud.ClearUndertaking
