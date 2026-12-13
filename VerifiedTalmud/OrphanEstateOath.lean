import VerifiedTalmud.Catalog

namespace Talmud.OrphanEstateOath
open Catalog

/- SOURCE: Ketubot 87a:8–10.
MODELING: Specific distinguishes these assets from my assets. Compare Rabbi Zakkai's permission for heirs to demand an oath with the general waiver and independent orphan-collection requirement endorsed by Shmuel. Compare practical outcomes only. -/

def demand (specific : Prop) (heirs : Prop) := heirs ∧ ¬specific

def collection (p : Person) (orphanClaim : Prop) := p=«shmuel-(amora)» ∧ orphanClaim

theorem specificWording (specific : Prop) (heirs : Prop) (orphanClaim : Prop) : heirs → orphanClaim → (collection «shmuel-(amora)» orphanClaim ∧ ¬demand specific heirs ↔ specific) := by
  unfold demand collection at *
  grind

theorem separateBases (specific : Prop) (heirs : Prop) (orphanClaim : Prop) : (orphanClaim → heirs) → (demand specific heirs ∧ ¬collection «shmuel-(amora)» orphanClaim ↔ heirs ∧ ¬specific ∧ ¬orphanClaim) := by
  unfold demand collection at *
  grind

end Talmud.OrphanEstateOath
