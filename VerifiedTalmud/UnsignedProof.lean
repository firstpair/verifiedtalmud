import VerifiedTalmud.Catalog

namespace Talmud.UnsignedProof
open Catalog
set_option autoImplicit false

def proofBy (p : Person) (f d s : Prop) := ¬f ∧ (p=«rabi» ∧ d ∨ p=«rabbi-meir» ∧ s)

theorem dispute (f d s : Prop) : (proofBy «rabi» f d s ∧ ¬proofBy «rabbi-meir» f d s) ↔ ¬f ∧ d ∧ ¬s := by
  have distinct : «rabi» ≠ «rabbi-meir» := by decide
  unfold proofBy at *
  grind

theorem fraud (d s : Prop) : (¬proofBy «rabi» True d s ∧ ¬proofBy «rabbi-meir» True d s) ∧ ((proofBy «rabi» False d s ↔ proofBy «rabbi-meir» False d s) ↔ (d ↔ s)) := by
  have distinct : «rabi» ≠ «rabbi-meir» := by decide
  unfold proofBy at *
  grind

end Talmud.UnsignedProof
