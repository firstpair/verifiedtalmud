import VerifiedTalmud.Catalog

namespace Talmud.CongregationFinish
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 2:2:5.
MODELING: For Samuel bar Eudaimon’s completion test use integer times and a strict cutoff. Keep the choice of amen open here. Compare Jerusalem Berakhot 3:2:4. -/

def fits (p : Person) (arrival duration limit : Nat) := p=«rebbi-samuel-b-eudaimon» ∧ arrival+duration<limit

theorem lead (a d l : Nat) : fits «rebbi-samuel-b-eudaimon» a d l ↔ d<l-a := by
  unfold fits at *
  grind

theorem robust (a d l : Nat) : fits «rebbi-samuel-b-eudaimon» a d l ↔ ∀ t, t≤d → fits «rebbi-samuel-b-eudaimon» a t l := by
  constructor
  · unfold fits; grind
  · intro h; exact h d (Nat.le_refl _)

end Talmud.CongregationFinish
