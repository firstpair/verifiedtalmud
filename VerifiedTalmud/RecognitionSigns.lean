import VerifiedTalmud.Catalog

namespace Talmud.RecognitionSigns
open Catalog
set_option autoImplicit false

def recognize (p : Person) (w d t : Nat) := p=«rabbi-meir» ∧ w≤t ∨ p=«rabbi-akiva» ∧ d≤t

theorem split (w d t : Nat) : (recognize «rabbi-meir» w d t ∧ ¬recognize «rabbi-akiva» w d t) ↔ w≤t ∧ t<d := by
  have distinct : «rabbi-meir» ≠ «rabbi-akiva» := by decide
  unfold recognize at *
  grind

theorem order (w d t : Nat) (h : w≤d) (k : recognize «rabbi-akiva» w d t) : recognize «rabbi-meir» w d t ∧ d-w≤t-w := by
  have distinct : «rabbi-meir» ≠ «rabbi-akiva» := by decide
  unfold recognize at *
  grind

end Talmud.RecognitionSigns
