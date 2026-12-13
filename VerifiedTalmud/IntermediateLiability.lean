import VerifiedTalmud.Catalog

namespace Talmud.IntermediateLiability
open Catalog

/- SOURCE: Bava Kamma 39b:10–11.
MODELING: Take positive loss and exact half payment in whole units. Rava places this forewarned case between complete exemption and full payment, without deciding the broader dispute. -/

def middle (p : Person) (loss : Nat) (paid : Nat) := p=rava ∧ paid+paid=loss ∧ 0<loss

theorem distinctFromExtremes (loss : Nat) (paid : Nat) : middle rava loss paid → 0<paid ∧ paid<loss := by
  unfold middle at *
  grind

theorem scalingLoss (loss : Nat) (paid : Nat) : middle rava loss paid → ∀ other, middle rava (loss+2) other → other=paid+1 := by
  unfold middle at *
  grind

end Talmud.IntermediateLiability
