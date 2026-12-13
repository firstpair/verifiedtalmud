import VerifiedTalmud.Catalog

namespace Talmud.TwoEruvTransfers
open Catalog

/- SOURCE: Eruvin 80a:5.
MODELING: Treat alley partnership and boundary eruv as the only categories. Transfer marks performance of the additional act in dispute. Test only satisfaction of this condition. -/

def ravOK (p : Person) (alley : Prop) (transfer : Prop) := p=rav ∧ (¬alley → transfer)

def otherOK (p : Person) (alley : Prop) (transfer : Prop) := p=«shmuel-(amora)» ∧ (alley → transfer)

theorem commonResult (alley : Prop) (transfer : Prop) : ravOK rav alley transfer ∧ otherOK «shmuel-(amora)» alley transfer ↔ transfer := by
  unfold ravOK otherOK at *
  grind

theorem identifyingTheCategory (alley : Prop) (transfer : Prop) : ¬transfer → (ravOK rav alley transfer ↔ alley) ∧ (otherOK «shmuel-(amora)» alley transfer ↔ ¬alley) := by
  unfold ravOK otherOK at *
  grind

end Talmud.TwoEruvTransfers
