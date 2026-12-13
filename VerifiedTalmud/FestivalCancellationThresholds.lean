import VerifiedTalmud.Catalog

namespace Talmud.FestivalCancellationThresholds
open Catalog

/- SOURCE: Moed Katan 19b:1–2.
MODELING: Compare pre-Festival thresholds for cancellation of the thirty-day decree. Keep the separate question of a missed haircut out of this test. Days count completed observance. -/

def earlier (days : Nat) := 8≤days

def shaul (p : Person) (days : Nat) := p=«abba-shaul» ∧ 7≤days

def shortTerm (days : Nat) := 3≤days

theorem singleDisputedCount (days : Nat) : shaul «abba-shaul» days ∧ ¬earlier days ↔ days=7 := by
  unfold earlier shaul at *
  grind

theorem onlyFirstDecree (days : Nat) : shortTerm days ∧ ¬shaul «abba-shaul» days ∧ ¬earlier days ↔ 3≤days ∧ days≤6 := by
  unfold earlier shaul shortTerm at *
  grind

end Talmud.FestivalCancellationThresholds
