import VerifiedTalmud.Catalog

namespace Talmud.FestivalBeginningArgument
open Catalog

/- SOURCE: Menachot 65b:8.
MODELING: Use one-based days in the seven-day festival. Test Ishmael's beginning requirement with any initial segment ending before the last day. Sunday denotes its position in that week. -/

def early (p : Person) (day : Nat) (earlyLimit : Nat) := p=«rabbi-yishmael-b-elisha» ∧ 1≤day ∧ day≤earlyLimit

def weekly (day : Nat) (sunday : Nat) := day=sunday

theorem compatibilityTest (day : Nat) (earlyLimit : Nat) (sunday : Nat) : 1≤sunday → weekly day sunday → (early «rabbi-yishmael-b-elisha» day earlyLimit ↔ sunday≤earlyLimit) := by
  unfold early weekly at *
  grind

theorem endOfFestival (day : Nat) (earlyLimit : Nat) (sunday : Nat) : earlyLimit<7 → sunday=7 → weekly day sunday → ¬early «rabbi-yishmael-b-elisha» day earlyLimit := by
  unfold early weekly at *
  grind

end Talmud.FestivalBeginningArgument
