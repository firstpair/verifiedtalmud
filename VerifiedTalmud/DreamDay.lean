import VerifiedTalmud.Catalog

namespace Talmud.DreamDay
open Catalog

/- SOURCE: Shabbat 11a:6.
MODELING: Compare Hisda's same-day requirement with Yosef's inclusion of Sabbath. Use a hypothetical weekday-only screen for contrast, without recommending any conduct. -/

def dayRule (p : Person) (dream : Nat) (observance : Nat) := p=«rav-chisda» ∧ observance=dream

def ordinary (dream : Nat) (observance : Nat) (sabbath : Prop) := observance=dream ∧ ¬sabbath

theorem conflictWithDeferral (dream : Nat) (observance : Nat) : dayRule «rav-chisda» dream observance → ∀ n : Nat, 0<n → ¬dayRule «rav-chisda» dream (observance+n) := by
  unfold dayRule at *
  grind

theorem addedDate (dream : Nat) (observance : Nat) (sabbath : Prop) : dayRule «rav-chisda» dream observance ∧ ¬ordinary dream observance sabbath ↔ sabbath ∧ observance=dream := by
  unfold dayRule ordinary at *
  grind

end Talmud.DreamDay
