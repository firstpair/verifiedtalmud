import VerifiedTalmud.Catalog

namespace Talmud.MenorahLevels
open Catalog

/- SOURCE: Menachot 28b:13–14.
MODELING: Reconstruct Shmuel’s report of an elder using a positive number of subdivisions per handbreadth. The first branch knob ends at nine and each later pair adds two. -/

def structureFits (p : Person) (u pairs top : Nat) := p=«shmuel-(amora)» ∧ 9*u+2*pairs*u+2*u+top=18*u

theorem topHeight (u t : Nat) : structureFits «shmuel-(amora)» u 2 t ↔ t=3*u := by
  unfold structureFits; simp; omega

theorem missing (u t : Nat) (k : u>0) (h : structureFits «shmuel-(amora)» u 1 t) : t>3*u := by
  unfold structureFits at h; simp at h; omega

end Talmud.MenorahLevels
