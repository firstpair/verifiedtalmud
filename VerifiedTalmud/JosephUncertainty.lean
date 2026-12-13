import VerifiedTalmud.Catalog

namespace Talmud.JosephUncertainty
open Catalog

/- SOURCE: Ketubot 111a:23.
MODELING: In the explanation of Joseph's oath distinguish general resurrection abroad from assurance of access to the passages. Model the latter as requiring both general availability and personal assurance. -/

def secure (p : Person) (righteous : Prop) (available : Prop) (assured : Prop) := p=«joseph» ∧ righteous ∧ available ∧ assured

theorem groundForConcern (righteous : Prop) (available : Prop) (assured : Prop) : righteous → available → (¬secure «joseph» righteous available assured ↔ ¬assured) := by
  unfold secure at *
  grind

theorem noGeographicalConclusion (assured : Prop) : ¬assured → ¬secure «joseph» True True assured ∧ ¬secure «joseph» True False assured := by
  unfold secure at *
  grind

end Talmud.JosephUncertainty
