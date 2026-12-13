import VerifiedTalmud.Catalog

namespace Talmud.ReunionIntervals
open Catalog

/- SOURCE: Berakhot 58b:6.
MODELING: Use completed calendar units. Test the intermediate formula before the twelve-month threshold and the distinct later formula. Do not convert calendar months to fixed numbers of days. -/

def shorter (p : Person) (days : Nat) (months : Nat) := p=«rabbi-yehoshua-b-levi» ∧ 30≤days ∧ months<12

def longer (p : Person) (months : Nat) := p=«rabbi-yehoshua-b-levi» ∧ 12≤months

theorem coverage (days : Nat) (months : Nat) : 30≤days → (shorter «rabbi-yehoshua-b-levi» days months ↔ ¬longer «rabbi-yehoshua-b-levi» months) := by
  unfold shorter longer at *
  grind

theorem transitionMonth (days : Nat) (months : Nat) : shorter «rabbi-yehoshua-b-levi» days months → (longer «rabbi-yehoshua-b-levi» (months+1) ↔ months=11) := by
  unfold shorter longer at *
  grind

end Talmud.ReunionIntervals
