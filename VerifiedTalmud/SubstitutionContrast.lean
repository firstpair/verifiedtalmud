import VerifiedTalmud.Catalog

namespace Talmud.SubstitutionContrast
open Catalog

/- SOURCE: Temurah 7a:12.
MODELING: Restrict to a permanent blemish and the contrast proposed in the quoted Mishnah between ordinary consecration and substitution. The surrounding prohibition is not decided. -/

def contrast (substitution : Prop) (permanent : Prop) (sanctity : Prop) := permanent → (sanctity ↔ substitution)

def blanket (permanent : Prop) (sanctity : Prop) := permanent → ¬sanctity

theorem failedGeneralization (substitution : Prop) (permanent : Prop) (sanctity : Prop) : contrast substitution permanent sanctity → (¬blanket permanent sanctity ↔ permanent ∧ substitution) := by
  unfold contrast blanket at *
  grind

theorem inferenceFromStatus (substitution : Prop) (permanent : Prop) (sanctity : Prop) : contrast substitution permanent sanctity → permanent → ¬sanctity → ¬substitution := by
  unfold contrast at *
  grind

end Talmud.SubstitutionContrast
