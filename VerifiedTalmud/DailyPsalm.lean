import VerifiedTalmud.Catalog

namespace Talmud.DailyPsalm
open Catalog

/- SOURCE: Berakhot 4b:16.
MODELING: Avina’s daily count tested on two consecutive days. Treat three as a minimum. No converse about ultimate reward. -/

def meets (p : Person) (first : Nat) (second : Nat) := p=«rabbi-avina» ∧ first≥3 ∧ second≥3

theorem minimalTotal (first : Nat) (second : Nat) : meets «rabbi-avina» first second → first+second=6 → first=second := by
  unfold meets at *
  grind

theorem poolingFails (total : Nat) : total≥6 → meets «rabbi-avina» 3 (total-3) ∧ ¬meets «rabbi-avina» 2 (total-2) := by
  unfold meets at *
  grind

end Talmud.DailyPsalm
