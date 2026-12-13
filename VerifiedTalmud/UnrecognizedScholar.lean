import VerifiedTalmud.Catalog

namespace Talmud.UnrecognizedScholar
open Catalog

/- SOURCE: Ketubot 62b:13–14.
MODELING: Hama bar Bisa's family episode supplies a counterexample to the necessity of his presence for a son of this quality. His own conditional wish is weaker than necessity. -/

def episode (p : Person) (away : Prop) (son : Prop) (incisive : Prop) := p=«rabbi-hama-b-bisa» ∧ away ∧ son ∧ incisive

def necessary (away : Prop) (son : Prop) (incisive : Prop) := son ∧ incisive → ¬away

def surmise (away : Prop) (son : Prop) (incisive : Prop) := ¬away → son ∧ incisive

theorem revealedCounterexample (away : Prop) (son : Prop) (incisive : Prop) : episode «rabbi-hama-b-bisa» away son incisive → ¬necessary away son incisive ∧ surmise away son incisive := by
  unfold episode necessary surmise at *
  grind

theorem roleOfRecognition (away : Prop) (son : Prop) (incisive : Prop) : away → incisive → (¬necessary away son incisive ↔ son) := by
  unfold necessary at *
  grind

end Talmud.UnrecognizedScholar
