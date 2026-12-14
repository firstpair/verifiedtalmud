import VerifiedTalmud.Catalog

namespace Talmud.GraveReportReversal
open Catalog

/- SOURCE: Ketubot 103b:13–14.
MODELING: Compare Hiyya's reported visit to Rabbi's grave with the proposed reversal. Use strict chronology, ignoring calendar coincidences. -/

def original (p : Person) (deathA : Nat) (deathB : Nat) (visit : Nat) := p=«rabbi-chiyya» ∧ deathB<visit ∧ visit<deathA

def reversal (p : Person) (deathA : Nat) (deathB : Nat) (visit : Nat) := p=rabi ∧ deathA<visit ∧ visit<deathB

theorem mutualExclusion (deathA : Nat) (deathB : Nat) (visit : Nat) : original «rabbi-chiyya» deathA deathB visit → ¬∃ n : Nat, reversal rabi deathA deathB n := by
  unfold original reversal at *
  grind

theorem testingAVacancy (deathA : Nat) (deathB : Nat) (visit : Nat) : reversal rabi deathA deathB visit → deathA+2≤deathB ∧ ¬original «rabbi-chiyya» deathA deathB visit := by
  unfold original reversal at *
  grind

end Talmud.GraveReportReversal
