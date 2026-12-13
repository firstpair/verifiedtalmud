import VerifiedTalmud.Catalog

namespace Talmud.PossessionMajorities
open Catalog

/- SOURCE: Jerusalem Talmud Demai 2:1:3.
MODELING: Use the conclusion assigning opposed majorities to Eleazar and Johanan. Partition the land into the two categories and leave the tie unassigned. -/

def division (jewish : Nat) (other : Nat) (total : Nat) := total=jewish+other

def one (p : Person) (other : Nat) (total : Nat) := p=«rabbi-elazar-b-pedat» ∧ 2*other>total

def two (p : Person) (jewish : Nat) (total : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 2*jewish>total

theorem exhaustionGap (jewish : Nat) (other : Nat) (total : Nat) : division jewish other total → (¬one «rabbi-elazar-b-pedat» other total ∧ ¬two «rabbi-yochanan-b-napacha» jewish total ↔ jewish=other) := by
  unfold division one two at *
  grind

theorem oddPartition (jewish : Nat) (other : Nat) (total : Nat) (t : Nat) : division jewish other total → total=2*t+1 → (one «rabbi-elazar-b-pedat» other total ∨ two «rabbi-yochanan-b-napacha» jewish total) ∧ ¬(one «rabbi-elazar-b-pedat» other total ∧ two «rabbi-yochanan-b-napacha» jewish total) := by
  unfold division one two at *
  grind

end Talmud.PossessionMajorities
