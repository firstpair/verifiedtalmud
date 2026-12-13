import VerifiedTalmud.Catalog

namespace Talmud.SabbathCountingModes
open Catalog

/- SOURCE: Shabbat 70a:6.
MODELING: Model Yose's two counting modes for a nonempty collection. Do not supply the missing conditions for choosing a mode. -/

def schedule (p : Person) (acts : Nat) (count : Nat) (separate : Prop) := p=«rabbi-yose-b-chalafta» ∧ 0<acts ∧ ((separate ∧ count=acts) ∨ (¬separate ∧ count=1))

theorem indistinguishableCases (acts : Nat) (count : Nat) : schedule «rabbi-yose-b-chalafta» acts count True ∧ schedule «rabbi-yose-b-chalafta» acts count False ↔ acts=1 ∧ count=1 := by
  unfold schedule at *
  grind

theorem diagnosticLowerBound (acts : Nat) (count : Nat) (separate : Prop) : schedule «rabbi-yose-b-chalafta» acts count separate → 1<count → separate ∧ acts=count := by
  unfold schedule at *
  grind

end Talmud.SabbathCountingModes
