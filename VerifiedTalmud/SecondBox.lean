import VerifiedTalmud.Catalog

namespace Talmud.SecondBox
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 7:3:3.
MODELING: Interpret majority as the second share exceeding the remainder. Distinguish Bar Kappara’s transmitted restriction from Johanan’s alternative where independent attribution is available. -/

def narrow (p : Person) (second : Nat) (other : Nat) (assignable : Prop) := p=«bar-kappara» ∧ assignable ∧ second>other

def wide (p : Person) (assignable : Prop) := p=«rabbi-yochanan-b-napacha» ∧ assignable

theorem disputedHalf (second : Nat) (other : Nat) (assignable : Prop) : wide «rabbi-yochanan-b-napacha» assignable ∧ ¬narrow «bar-kappara» second other assignable ↔ assignable ∧ 2*second≤second+other := by
  unfold narrow wide at *
  grind

theorem turningPoint (second : Nat) (other : Nat) (assignable : Prop) : ¬narrow «bar-kappara» second other assignable ∧ narrow «bar-kappara» (second+1) other assignable ↔ assignable ∧ second=other := by
  unfold narrow at *
  grind

end Talmud.SecondBox
