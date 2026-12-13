import VerifiedTalmud.Catalog

namespace Talmud.DemaiAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 2:1:3.
MODELING: Hanina adduces Meir's stringent treatment of stains to support the attribution in demai. Test the additional assumption of uniform stringency. -/

def exampleCase (p : Person) (stains : Prop) := p=«rabbi-meir» ∧ stains

def uniform (stains : Prop) (demai : Prop) := stains ↔ demai

theorem costOfRejectingTheAnalogy (stains : Prop) (demai : Prop) : exampleCase «rabbi-meir» stains → (¬demai ↔ ¬uniform stains demai) := by
  unfold exampleCase uniform at *
  grind

theorem directionMatters (stains : Prop) (demai : Prop) : exampleCase «rabbi-meir» stains → ((demai → stains) ∧ ¬(stains → demai) ↔ ¬demai) := by
  unfold exampleCase at *
  grind

end Talmud.DemaiAnalogy
