import VerifiedTalmud.Catalog

namespace Talmud.FirstExpressionTiming
open Catalog

/- SOURCE: Zevachim 30a:14–15.
MODELING: Use only Yehuda's explicit time-first condition as Rav Dimi's cited precedent for Meir's first-expression principle. No conclusion about simultaneous intent. -/

def timeFirst (p : Person) (time : Nat) (place : Nat) := p=«rabbi-yehudah-b-ilai» ∧ time<place

theorem commonshift (time : Nat) (place : Nat) : ∀ n : Nat, timeFirst «rabbi-yehudah-b-ilai» (time+n) (place+n) ↔ timeFirst «rabbi-yehudah-b-ilai» time place := by
  unfold timeFirst at *
  grind

theorem lossOfPrecedence (time : Nat) (place : Nat) : timeFirst «rabbi-yehudah-b-ilai» time place → ∀ n : Nat, ¬timeFirst «rabbi-yehudah-b-ilai» (time+n) place ↔ place-time≤n := by
  unfold timeFirst at *
  grind

end Talmud.FirstExpressionTiming
