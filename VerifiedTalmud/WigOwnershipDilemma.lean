import VerifiedTalmud.Catalog

namespace Talmud.WigOwnershipDilemma
open Catalog

/- SOURCE: Sanhedrin 112a:16–17.
MODELING: Model Rava's attached exclusion and the two classifications of an unattached stored wig. Leave its clothing status open. -/

def test (p : Person) (attached : Prop) (stored : Prop) (clothing : Prop) (included : Prop) := p=rava ∧ (included ↔ ¬attached ∧ stored ∧ ¬clothing)

theorem localization (attached : Prop) (stored : Prop) (clothing : Prop) (included : Prop) : test rava attached stored clothing included → ∀ b : Prop, test rava attached stored (¬clothing) b → (¬(b ↔ included) ↔ ¬attached ∧ stored) := by
  unfold test at *
  grind

theorem disambiguatingExclusion (attached : Prop) (stored : Prop) (clothing : Prop) (included : Prop) : test rava attached stored clothing included → stored → ¬included → (¬clothing → attached) := by
  unfold test at *
  grind

end Talmud.WigOwnershipDilemma
