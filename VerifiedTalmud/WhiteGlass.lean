import VerifiedTalmud.Catalog

namespace Talmud.WhiteGlass
open Catalog

/- SOURCE: Sotah 48b:15.
MODELING: Track only what is listed as lost. Silence leaves additional entries open. Compare Ammi with the baraita including its further variant. -/

def report (p : Person) (silk : Prop) (glass : Prop) := p=«rabbi-ammi» ∧ silk ∧ glass

def teaching (silk : Prop) (glass : Prop) (chariots : Prop) := silk ∧ glass ∧ chariots

def variant (silk : Prop) (glass : Prop) (chariots : Prop) (wine : Prop) := silk ∧ glass ∧ chariots ∧ wine

theorem twoAdditions (silk : Prop) (glass : Prop) (chariots : Prop) (wine : Prop) : report «rabbi-ammi» silk glass → (variant silk glass chariots wine ↔ chariots ∧ wine) := by
  unfold report variant at *
  grind

theorem intermediateWitness (silk : Prop) (glass : Prop) (chariots : Prop) (wine : Prop) : report «rabbi-ammi» silk glass ∧ teaching silk glass chariots ∧ ¬variant silk glass chariots wine ↔ silk ∧ glass ∧ chariots ∧ ¬wine := by
  unfold report teaching variant at *
  grind

end Talmud.WhiteGlass
