import VerifiedTalmud.Catalog
/-! 20a:19. Rava attributes the fixed four and five day advances to Others. Use the advances as hypotheses. Count weeks through a sequence of ordinary and intercalated years, without deriving the length of a historical calendar year. -/
namespace Talmud.CycleWeekdays
open Catalog

def shift (p : Person) (years : List Bool) :=
  if p = «rava» then (years.map fun leap => if leap then 5 else 4).sum else 0
theorem formula (l : List Bool) : shift «rava» l = 4*l.length + l.count true := by
  simp only [shift,ite_true]
  induction l with
  | nil => simp
  | cons b t ih => cases b <;> simp at * <;> omega
theorem commute (x y : List Bool) : shift «rava» (x++y) % 7 = shift «rava» (y++x) % 7 := by
  rw [formula,formula]; simp [List.count_append,Nat.add_comm]
theorem seven (l : List Bool) (h : l.length = 7) :
    shift «rava» l % 7 = 0 ↔ l.count true = 0 ∨ l.count true = 7 := by
  have := List.count_le_length (a := true) (l := l)
  rw [formula]; omega
theorem oneLeap (l : List Bool) (h : l.length = 7) (c : l.count true = 1) :
    shift «rava» l % 7 = 1 := by rw [formula,h,c]

end Talmud.CycleWeekdays
