import VerifiedTalmud.Catalog

namespace Talmud.SurplusSubstitution
open Catalog
set_option autoImplicit false

def surplus (p : Person) (i t : Prop) := i ∧ (p=«shimon-bar-yochai» ∧ ¬t ∨ p=«rabbi-eliezer-b-hyrcanus» ∧ t)

theorem nonunique (i : Prop) : (surplus «shimon-bar-yochai» i False ∧ surplus «rabbi-eliezer-b-hyrcanus» i True) ↔ i := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold surplus at *
  grind

theorem diagnosis (i t : Prop) (x : surplus «shimon-bar-yochai» i t ∨ surplus «rabbi-eliezer-b-hyrcanus» i t) : (t ↔ surplus «rabbi-eliezer-b-hyrcanus» i t) ∧ (¬t ↔ surplus «shimon-bar-yochai» i t) := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold surplus at *
  grind

end Talmud.SurplusSubstitution
