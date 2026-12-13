import VerifiedTalmud.Catalog

namespace Talmud.SurfaceRemoval
open Catalog

/- SOURCE: Chullin 92b:14.
MODELING: Compare the first two reported practices with the surface-only practice preferred by Abaye. Do not infer the missing continuation of his proof. -/

def completeCut (p : Person) (total : Nat) (removed : Nat) := p=«rabbi-yochanan-b-napacha» ∧ removed=total

def surface (p : Person) (outside : Nat) (removed : Nat) := p=abaye ∧ removed=outside

theorem disagreementMeasure (outside : Nat) (inside : Nat) (total : Nat) (removed : Nat) : total=outside+inside → surface abaye outside removed → total-removed=inside ∧ (¬completeCut «rabbi-yochanan-b-napacha» total removed ↔ inside>0) := by
  unfold completeCut surface at *
  grind

theorem majorityRemoval (outside : Nat) (inside : Nat) (total : Nat) (removed : Nat) : total=outside+inside → surface abaye outside removed → (2*removed>total ↔ outside>inside) := by
  unfold surface at *
  grind

end Talmud.SurfaceRemoval
