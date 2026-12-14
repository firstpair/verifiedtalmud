import VerifiedTalmud.Catalog

namespace Talmud.SabbathDamagesInterpretation
open Catalog

/- SOURCE: Bava Kamma 37a:5–6.
MODELING: Measure damages in even units and count successive unremarkable Sabbaths. Apply the half rule after reversion. -/

def amount (p : Person) (half : Nat) (paid : Nat) (weeks : Nat) (sabbath : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((weeks<3 ∧ sabbath ∧ paid=half+half) ∨ (weeks≥3 ∨ ¬sabbath) ∧ paid=half)

theorem distinctAward (half : Nat) (paid : Nat) (weeks : Nat) (sabbath : Prop) : amount «rabbi-yehudah-b-ilai» half paid weeks sabbath → 0<half → (half<paid ↔ weeks<3 ∧ sabbath) := by
  unfold amount at *
  grind

theorem reversion (half : Nat) (paid : Nat) (weeks : Nat) (sabbath : Prop) : amount «rabbi-yehudah-b-ilai» half paid weeks sabbath → 3≤weeks → paid=half := by
  unfold amount at *
  grind

end Talmud.SabbathDamagesInterpretation
