import VerifiedTalmud.Catalog

namespace Talmud.FleetingTwilight
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:1:14–15.
MODELING: Express the interval of Rabbi Nehemiah's half mil in positive ticks. Compare locating the brief moment at its end with treating each tick as a candidate. Zero is the origin outside the interval. -/

def possible (p : Person) (span : Nat) (tick : Nat) := p=«rabbi-nehemiyah» ∧ 0<tick ∧ tick≤span

def terminal (span : Nat) (tick : Nat) := 0<tick ∧ tick=span

theorem earlierCandidates (span : Nat) (tick : Nat) : possible «rabbi-nehemiyah» span tick ∧ ¬terminal span tick ↔ 0<tick ∧ tick<span := by
  unfold possible terminal at *
  grind

theorem twoWitnesses (span : Nat) (tick : Nat) (earlier : Nat) : possible «rabbi-nehemiyah» span earlier → possible «rabbi-nehemiyah» span tick → earlier<tick → 2≤span ∧ ¬terminal span earlier := by
  unfold possible terminal at *
  grind

end Talmud.FleetingTwilight
