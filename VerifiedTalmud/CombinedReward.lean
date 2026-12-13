import VerifiedTalmud.Catalog

namespace Talmud.CombinedReward
open Catalog

/- SOURCE: Eruvin 54b:22.
MODELING: English supplies the name Perida for this continuation. Compare the announced alternatives with the final double grant. A year award is measured by the stated increment. -/

def first (years : Nat) := years=400

def second (communal : Prop) := communal

def combined (p : Person) (years : Nat) (communal : Prop) := p=«rabbi-perida» ∧ years=400 ∧ communal

theorem notExclusive (years : Nat) (communal : Prop) : combined «rabbi-perida» years communal → (first years ∨ second communal) ∧ ¬(first years ↔ ¬second communal) := by
  unfold first second combined at *
  grind

theorem preferencePreserved (years : Nat) (communal : Prop) : second communal → (combined «rabbi-perida» years communal ↔ first years) := by
  unfold first second combined at *
  grind

end Talmud.CombinedReward
