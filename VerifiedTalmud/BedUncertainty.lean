import VerifiedTalmud.Catalog

namespace Talmud.BedUncertainty
open Catalog
set_option autoImplicit false

def quality (p : Person) (v d t : Nat) := p=«rabbi-yishmael-b-elisha» ∧ v≤t ∨ p=«rabbi-akiva» ∧ d≤t

theorem gap (v d t : Nat) : (quality «rabbi-yishmael-b-elisha» v d t ∧ ¬quality «rabbi-akiva» v d t) ↔ v≤t ∧ t<d := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold quality at *
  grind

theorem inferior (v d : Nat) (x : v≤d) : (quality «rabbi-akiva» v d v ↔ v=d) ∧ quality «rabbi-yishmael-b-elisha» v d v ∧ quality «rabbi-akiva» v d d := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold quality at *
  grind

end Talmud.BedUncertainty
