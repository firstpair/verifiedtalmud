import VerifiedTalmud.Catalog

namespace Talmud.DisagreementAndOxClass
open Catalog

/- SOURCE: Bava Kamma 39b:18.
MODELING: Compare Abaye's reading of disagreement with Rava's reading of agreement. Ox class is the alternative proposed by the objection, not a logical consequence of agreement. -/

def dispute (p : Person) (first : Prop) (second : Prop) := p=abaye ∧ ¬(first ↔ second)

def unity (p : Person) (first : Prop) (second : Prop) := p=rava ∧ (first ↔ second)

theorem possibleVerdicts (first : Prop) (second : Prop) : dispute abaye first second ∨ unity rava first second → (second ↔ ¬(first ↔ dispute abaye first second)) := by
  unfold dispute unity at *
  grind

theorem reclassifyingTheDispute (first : Prop) (second : Prop) : unity rava first second → ∀ a b : Prop, dispute abaye a b → ((first ↔ a) ↔ ¬(second ↔ b)) := by
  unfold dispute unity at *
  grind

end Talmud.DisagreementAndOxClass
