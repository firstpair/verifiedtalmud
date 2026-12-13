import VerifiedTalmud.Catalog

namespace Talmud.RingObjection
open Catalog

/- SOURCE: Chullin 72a:2.
MODELING: Use Rava’s counterexample to treating eventual exit as the sole distinguishing feature in Rabba’s proposal. -/

def explanation (p : Person) (fetusExit : Prop) (ringExit : Prop) (distinct : Prop) := p=«rabbah-b-nachmani» ∧ (distinct → fetusExit ∧ ¬ringExit)

def reply (p : Person) (ringExit : Prop) := p=rava ∧ ringExit

theorem rejectedCriterion (fetusExit : Prop) (ringExit : Prop) (distinct : Prop) : reply rava ringExit → explanation «rabbah-b-nachmani» fetusExit ringExit distinct → ¬distinct := by
  unfold explanation reply at *
  grind

theorem necessaryContrast (fetusExit : Prop) (ringExit : Prop) (distinct : Prop) : fetusExit → distinct → (explanation «rabbah-b-nachmani» fetusExit ringExit distinct ↔ ¬reply rava ringExit) := by
  unfold explanation reply at *
  grind

end Talmud.RingObjection
