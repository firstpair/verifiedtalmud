import VerifiedTalmud.Catalog

namespace Talmud.DecreeStages
open Catalog

/- SOURCE: Avodah Zarah 36b:17.
MODELING: Compare the final three successive scopes. David’s stage includes the earlier prohibition. The later extension belongs to students of both schools. -/

def torah (married : Prop) (israel : Prop) := israel ∧ married

def david (p : Person) (married : Prop) (israel : Prop) := p=«king-david» ∧ (torah israel married ∨ israel ∧ ¬married)

theorem firstExtension (married : Prop) (israel : Prop) : david «king-david» married israel ∧ ¬torah married israel ↔ israel ∧ ¬married := by
  unfold david torah
  grind

theorem laterExtension (married : Prop) (israel : Prop) : ¬david «king-david» married israel ↔ ¬israel := by
  unfold david torah
  grind

end Talmud.DecreeStages
