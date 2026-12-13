import VerifiedTalmud.Catalog

namespace Talmud.VintnersHen
open Catalog

/- SOURCE: Bava Metzia 86b:6.
MODELING: Compare Yohanan’s species choice with Ameimar’s more detailed description, holding the vineyard setting and feeding constant. Step measures maximum stride. -/

def broad (p : Person) (hen : Prop) := p=«rabbi-yochanan-b-napacha» ∧ hen

def detail (p : Person) (step : Nat) (reed : Nat) (hen : Prop) (black : Prop) := p=«amemar» ∧ hen ∧ black ∧ step<reed

theorem extraCriteria (step : Nat) (reed : Nat) (hen : Prop) (black : Prop) : broad «rabbi-yochanan-b-napacha» hen → (¬detail «amemar» step reed hen black ↔ ¬black ∨ reed≤step) := by
  unfold broad detail at *
  grind

theorem sensitiveBoundary (step : Nat) (reed : Nat) (hen : Prop) (black : Prop) : detail «amemar» step reed hen black → (¬detail «amemar» (step+1) reed hen black ↔ step+1=reed) := by
  unfold detail at *
  grind

end Talmud.VintnersHen
