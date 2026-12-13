import VerifiedTalmud.Catalog

namespace Talmud.DistractedTravel
open Catalog

/- SOURCE: Sukkah 25a:4–10.
MODELING: Compare Huna’s initial mitzva reading for the groom with the later restriction to preoccupation arising from that mitzva. Do not generalize the latter to every emissary. -/

def initial (p : Person) (duty : Prop) := p=«rav-huna» ∧ duty
def finalTest (p : Person) (duty burden : Prop) := initial p duty ∧ burden

theorem gap (d b : Prop) : initial «rav-huna» d ∧ ¬finalTest «rav-huna» d b ↔ d ∧ ¬b := by
  unfold finalTest initial; grind

theorem other (d b : Prop) : b ∧ ¬finalTest «rav-huna» d b ↔ b ∧ ¬d := by
  unfold finalTest initial; grind

end Talmud.DistractedTravel
