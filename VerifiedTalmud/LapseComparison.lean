import VerifiedTalmud.Catalog

namespace Talmud.LapseComparison
open Catalog
set_option autoImplicit false

def lapse (p : Person) (i t : Prop) := p=«rabbi-akiva» ∧ i ∨ p=«rabbi-yishmael-b-elisha» ∧ (i ∨ t)

theorem difference (i t : Prop) : (lapse «rabbi-yishmael-b-elisha» i t ∧ ¬ lapse «rabbi-akiva» i t) ↔ t ∧ ¬i := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold lapse at *
  grind

theorem shared (i t : Prop) (x : lapse «rabbi-akiva» i t) : lapse «rabbi-yishmael-b-elisha» i t ∧ lapse «rabbi-yishmael-b-elisha» i (¬t) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold lapse at *
  grind

end Talmud.LapseComparison
