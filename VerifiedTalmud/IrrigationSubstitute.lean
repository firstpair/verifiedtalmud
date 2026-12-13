import VerifiedTalmud.Catalog

namespace Talmud.IrrigationSubstitute
open Catalog

/- SOURCE: Ketubot 105a:14.
MODELING: Huna requests replacement labor for judicial time. Model equal rates and no excess credit. -/

def cost (p : Person) (work : Nat) (cover : Nat) (loss : Nat) := p=«rav-huna» ∧ loss=work-cover

theorem completeReplacement (work : Nat) (cover : Nat) (loss : Nat) : cost «rav-huna» work cover loss → (loss=0 ↔ work≤cover) := by
  unfold cost at *
  grind

theorem marginalRelief (work : Nat) (cover : Nat) (loss : Nat) : cost «rav-huna» work cover loss → (work-(cover+1)<loss ↔ cover<work) := by
  unfold cost at *
  grind

end Talmud.IrrigationSubstitute
