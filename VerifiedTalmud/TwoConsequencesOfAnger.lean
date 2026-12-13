import VerifiedTalmud.Catalog

namespace Talmud.TwoConsequencesOfAnger
open Catalog

/- SOURCE: Nedarim 22a:9–10.
MODELING: Read the two warnings transmitted by Samuel bar Nahmani as conditional claims only. No clinical inference is intended. -/

def warning (p : Person) (anger : Prop) (first : Prop) (second : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ (anger → first) ∧ (anger → second)

theorem incompletePair (anger : Prop) (first : Prop) (second : Prop) : warning «rabbi-shmuel-b-nahmani» anger first second → ¬(first ↔ second) → ¬anger := by
  unfold warning at *
  grind

theorem noConverse (first : Prop) (second : Prop) : first → second → warning «rabbi-shmuel-b-nahmani» True first second ∧ warning «rabbi-shmuel-b-nahmani» False first second := by
  unfold warning at *
  grind

end Talmud.TwoConsequencesOfAnger
