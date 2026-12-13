import VerifiedTalmud.Catalog

namespace Talmud.SevenRecoveries
open Catalog

/- SOURCE: Sanhedrin 7a:10.
MODELING: Count one recovery per fall in Shmuel's comparison of the proverb and verse. Use a completed series, not a prediction. -/

def series (p : Person) (falls : Nat) (rises : Nat) (unrecovered : Nat) := p=«shmuel-(amora)» ∧ falls=7 ∧ rises+unrecovered=falls

theorem completeRecovery (falls : Nat) (rises : Nat) (unrecovered : Nat) : series «shmuel-(amora)» falls rises unrecovered → (unrecovered=0 ↔ rises=7) := by
  unfold series at *
  grind

theorem singleUnresolvedFall (falls : Nat) (rises : Nat) (unrecovered : Nat) : series «shmuel-(amora)» falls rises unrecovered → 0<unrecovered → rises<7 ∧ (unrecovered=1 ↔ rises=6) := by
  unfold series at *
  grind

end Talmud.SevenRecoveries
