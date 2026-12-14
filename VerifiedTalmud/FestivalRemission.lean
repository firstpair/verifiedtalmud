import VerifiedTalmud.Catalog

namespace Talmud.FestivalRemission
open Catalog

/- SOURCE: Nazir 15a:6–7.
MODELING: Model the two cited advance intervals as inclusive thresholds without deciding the broader attribution question. -/

def seven (elapsed : Nat) := 3≤elapsed

def thirty (elapsed : Nat) := 8≤elapsed

theorem independentRelease (elapsed : Nat) : seven elapsed ∧ ¬thirty elapsed ↔ 3≤elapsed ∧ elapsed≤7 := by
  unfold seven thirty at *
  grind

theorem requiredAdvance (elapsed : Nat) : seven elapsed → ¬thirty elapsed → ∀ n : Nat, thirty (elapsed+n) ↔ 8-elapsed≤n := by
  unfold seven thirty at *
  grind

end Talmud.FestivalRemission
