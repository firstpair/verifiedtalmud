import VerifiedTalmud.Catalog

namespace Talmud.BetrothalDefeater
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 1:1:15.
MODELING: Abun bar Hiyya poses the counterexample. Zeira distinguishes a separate scriptural exclusion. The opening question concerns a widow and high priest. -/

def simple (recognized : Prop) (release : Prop) := recognized → release

def qualified (p : Person) (recognized : Prop) (exceptional : Prop) (release : Prop) := p=«rav-zera» ∧ (recognized → ¬exceptional → release)

theorem counterexampleLocalized (recognized : Prop) (exceptional : Prop) (release : Prop) : qualified «rav-zera» recognized exceptional release ∧ ¬simple recognized release ↔ exceptional ∧ recognized ∧ ¬release := by
  unfold simple qualified at *
  grind

theorem widowInference (recognized : Prop) (exceptional : Prop) (release : Prop) : qualified «rav-zera» recognized exceptional release → recognized → ¬exceptional → release := by
  unfold qualified at *
  grind

end Talmud.BetrothalDefeater
