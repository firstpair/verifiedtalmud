import VerifiedTalmud.Catalog

namespace Talmud.EquidistantCities
open Catalog

/- SOURCE: Bekhorot 18a:5–6.
MODELING: Model the two branches of the exact equality hypothesis and the sages' one joint offering. Inclusive denotes reading nearest as including tied cities. -/

def alternatives (count : Nat) (exact : Prop) (inclusive : Prop) := (exact ∧ inclusive → count=2) ∧ (exact ∧ ¬inclusive → count=0)

def elim (count : Nat) :=  count=1

theorem rulingOutExactness (count : Nat) (exact : Prop) (inclusive : Prop) : alternatives count exact inclusive → elim count → ¬exact := by
  unfold alternatives elim
  by_cases h : inclusive <;> grind

theorem recoveringInterpretation (count : Nat) (exact : Prop) (inclusive : Prop) : alternatives count exact inclusive → exact → 0<count → inclusive ∧ count=2 := by
  unfold alternatives at *
  grind

end Talmud.EquidistantCities
