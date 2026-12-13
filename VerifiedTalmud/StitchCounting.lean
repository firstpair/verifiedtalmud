import VerifiedTalmud.Catalog

namespace Talmud.StitchCounting
open Catalog

/- SOURCE: Bava Kamma 119b:4.
MODELING: Jeremiah leaves open whether an outward and return motion count once or twice. Use completed pairs and the three-stitch ceiling. -/

def permitted (p : Person) (double : Bool) (pairs : Nat) := p=«rabbi-yirmeyah» ∧ (if double then 2*pairs else pairs)≤3

theorem gap (n : Nat) : permitted «rabbi-yirmeyah» false n ∧ ¬permitted «rabbi-yirmeyah» true n ↔ n=2 ∨ n=3 := by
  simp [permitted]; omega

theorem both (n : Nat) : permitted «rabbi-yirmeyah» false n ∧ permitted «rabbi-yirmeyah» true n ↔ n≤1 := by
  simp [permitted]; omega

end Talmud.StitchCounting
