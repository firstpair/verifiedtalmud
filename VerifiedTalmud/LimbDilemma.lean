import VerifiedTalmud.Catalog

namespace Talmud.LimbDilemma
open Catalog
set_option autoImplicit false

def resolved (p : Person) (a k : Prop) := p=«rav-hama-b-gurya» ∧ (a ∧ k)

theorem versions (a k b : Prop) : (resolved «rav-hama-b-gurya» a k ∧ ¬ resolved «rav-hama-b-gurya» a b) ↔ a ∧ k ∧ ¬b := by
  unfold resolved at *
  grind

theorem negative (a k : Prop) (x : a) : (¬ resolved «rav-hama-b-gurya» a k ↔ ¬k) ∧ resolved «rav-hama-b-gurya» a True := by
  unfold resolved at *
  grind

end Talmud.LimbDilemma
