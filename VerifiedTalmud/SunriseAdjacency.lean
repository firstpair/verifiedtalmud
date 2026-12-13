import VerifiedTalmud.Catalog

namespace Talmud.SunriseAdjacency
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:2:5.
MODELING: Model Mar Uqba’s account of timing recitation so that prayer immediately follows at sunrise. Length includes any intervening prescribed text. -/

def aligned (p : Person) (start : Nat) (length : Nat) (sunrise : Nat) := p=«mar-ukva» ∧ start+length=sunrise

theorem startCondition (start : Nat) (length : Nat) (sunrise : Nat) : length≤sunrise → (aligned «mar-ukva» start length sunrise ↔ start=sunrise-length) := by
  unfold aligned at *
  grind

theorem delayedStart (start : Nat) (length : Nat) (sunrise : Nat) (delay : Nat) : aligned «mar-ukva» start length sunrise → (aligned «mar-ukva» (start+delay) length sunrise ↔ delay=0) := by
  unfold aligned at *
  grind

end Talmud.SunriseAdjacency
