import VerifiedTalmud.Catalog

namespace Talmud.AdjacentStones
open Catalog

/- SOURCE: Avodah Zarah 49b:18–20.
MODELING: Restrict to adjacent groups of two or three. Compare Ishmael’s count with the Rabbis’ appearance of association and the objection that a uniform fragment rule cannot distinguish counts. -/

def countRule (p : Person) (number : Nat) := p=«rabbi-yishmael-b-elisha» ∧ number=3

def appearance (associated : Prop) := associated

theorem disagreementCases (number : Nat) (associated : Prop) : (number=2 ∨ number=3) → (¬(countRule «rabbi-yishmael-b-elisha» number ↔ appearance associated) ↔ (number=2 ∧ associated) ∨ (number=3 ∧ ¬associated)) := by
  unfold countRule appearance at *
  grind

theorem uniformRuleFails (associated : Prop) : ¬((countRule «rabbi-yishmael-b-elisha» 2 ↔ associated) ∧ (countRule «rabbi-yishmael-b-elisha» 3 ↔ associated)) := by
  unfold countRule at *
  grind

end Talmud.AdjacentStones
