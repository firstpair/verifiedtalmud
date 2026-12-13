import VerifiedTalmud.Catalog

namespace Talmud.ThreeCropBlessing
open Catalog

/- SOURCE: Bava Metzia 107a:14–15.
MODELING: Use Johanan's three equal agricultural shares in indivisible units. No practical investment prescription follows from this interpretation. -/

def thirds (p : Person) (grain : Nat) (olive : Nat) (vine : Nat) (total : Nat) := p=«rabbi-yochanan-b-napacha» ∧ total=grain+olive+vine ∧ grain=olive ∧ olive=vine

theorem remainderObstruction (grain : Nat) (olive : Nat) (vine : Nat) (total : Nat) : ∀ n, (total=3*n+1 ∨ total=3*n+2) → ¬thirds «rabbi-yochanan-b-napacha» grain olive vine total := by
  unfold thirds at *
  grind

theorem balancedExpansion (grain : Nat) (olive : Nat) (vine : Nat) (total : Nat) : thirds «rabbi-yochanan-b-napacha» grain olive vine total → ∀ a b c, thirds «rabbi-yochanan-b-napacha» a b c (total+3) → a=grain+1 ∧ b=olive+1 ∧ c=vine+1 := by
  unfold thirds at *
  grind

end Talmud.ThreeCropBlessing
