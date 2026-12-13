import VerifiedTalmud.Catalog

namespace Talmud.VesselJoining
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 3:2:4.
MODELING: Use Akiva’s joining example for one eligible vessel with positive partial contact. Compare direct contact alone to disqualification of all its contents. -/

def joined (p : Person) (total : Nat) (touched : Nat) (affected : Nat) := p=Person.akiva ∧ touched>0 ∧ touched≤total ∧ affected=total

theorem additionalReach (total : Nat) (touched : Nat) (affected : Nat) : joined Person.akiva total touched affected → affected-touched=total-touched ∧ (touched<affected ↔ touched<total) := by
  unfold joined at *
  grind

theorem majorityReversal (total : Nat) (touched : Nat) (affected : Nat) : joined Person.akiva total touched affected → (touched<affected-touched ↔ 2*touched<total) := by
  unfold joined at *
  grind

end Talmud.VesselJoining
