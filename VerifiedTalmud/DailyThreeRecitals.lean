import VerifiedTalmud.Catalog

namespace Talmud.DailyThreeRecitals
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:1:27.
MODELING: Credit each of Rabbi Yehuda's three recitations at most once per day. No claim about the rationales for the blessings. -/

def credits (p : Person) (days : Nat) (first : Nat) (second : Nat) (third : Nat) (total : Nat) := p=«rabbi-yehudah-b-ilai» ∧ first≤days ∧ second≤days ∧ third≤days ∧ total=first+second+third

theorem fullCredit (days : Nat) (first : Nat) (second : Nat) (third : Nat) (total : Nat) : credits «rabbi-yehudah-b-ilai» days first second third total → (total=3*days ↔ first=days ∧ second=days ∧ third=days) := by
  unfold credits at *
  grind

theorem missingOccasions (days : Nat) (first : Nat) (second : Nat) (third : Nat) (total : Nat) : credits «rabbi-yehudah-b-ilai» days first second third total → days-third≤3*days-total ∧ days-second≤3*days-total ∧ days-first≤3*days-total := by
  unfold credits at *
  grind

end Talmud.DailyThreeRecitals
