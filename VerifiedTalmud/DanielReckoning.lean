import VerifiedTalmud.Catalog

namespace Talmud.DanielReckoning
open Catalog

/- SOURCE: Megillah 12a:2.
MODELING: Rava infers prior error from Daniel’s renewed calculation. Compare the inference with a hypothetical model allowing independent checking as another reason. -/

def reading (p : Person) (reconsidered : Prop) (error : Prop) := p=rava ∧ (reconsidered → error)

def alternative (reconsidered : Prop) (error : Prop) (checking : Prop) := reconsidered → error ∨ checking

theorem countermodel (reconsidered : Prop) (error : Prop) (checking : Prop) : alternative reconsidered error checking ∧ ¬reading rava reconsidered error ↔ reconsidered ∧ checking ∧ ¬error := by
  unfold reading alternative at *
  grind

theorem excludingAlternative (reconsidered : Prop) (error : Prop) (checking : Prop) : ¬checking → (reading rava reconsidered error ↔ alternative reconsidered error checking) := by
  unfold reading alternative at *
  grind

end Talmud.DanielReckoning
