import VerifiedTalmud.Catalog

namespace Talmud.PreservedLearning
open Catalog

/- SOURCE: Menachot 99b:6.
MODELING: The joint teaching of Rabbi Yohanan and Rabbi Elazar pairs two implications. Compare two instances of this teaching without using the parallel forty-day periods as an independent proof of either implication. -/

def teaching (p : Person) (keepsA : Prop) (soulA : Prop) := (p=«rabbi-yochanan-b-napacha» ∨ p=«rabbi-elazar-b-pedat») ∧ (keepsA → soulA) ∧ (¬keepsA → ¬soulA)

theorem discriminatingObservations (keepsA : Prop) (soulA : Prop) (keepsB : Prop) (soulB : Prop) : teaching «rabbi-yochanan-b-napacha» keepsA soulA → teaching «rabbi-elazar-b-pedat» keepsB soulB → ((soulA ↔ soulB) ↔ (keepsA ↔ keepsB)) := by
  unfold teaching at *
  grind

theorem missingConverse (keepsA : Prop) (soulA : Prop) : (keepsA → soulA) → (¬teaching «rabbi-yochanan-b-napacha» keepsA soulA ↔ soulA ∧ ¬keepsA) := by
  unfold teaching at *
  grind

end Talmud.PreservedLearning
