import VerifiedTalmud.Catalog

namespace Talmud.FormerSuitability
open Catalog

/- SOURCE: Menachot 47b:14–20.
MODELING: Zeira progressively narrows the precedent Jeremiah needs. Hold present unfitness for its own designation and fitness for another fixed. Test prior fitness, original designation at performance, and absence of the special peace-offering analogy. -/

def precedent (p : Person) (before : Prop) (original : Prop) (exceptional : Prop) := p=«rav-zera» ∧ (before ∧ original ∧ ¬exceptional)

theorem criterion (before : Prop) (original : Prop) (exceptional : Prop) (h : before) : ¬precedent «rav-zera» before original exceptional ↔ ¬original ∨ exceptional := by
  unfold precedent at *
  grind

theorem consequence (before : Prop) (original : Prop) (exceptional : Prop) : precedent «rav-zera» before original False ∧ ¬precedent «rav-zera» before original exceptional ↔ before ∧ original ∧ exceptional := by
  unfold precedent at *
  grind

end Talmud.FormerSuitability
