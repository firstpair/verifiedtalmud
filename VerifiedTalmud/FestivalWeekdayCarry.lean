import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 54b:10. Others give advances of four weekdays in an ordinary year and five in an intercalated year.
MODEL: Compose these stated increments by counting elapsed whole weeks with residual weekday shift. No other calendar convention is assumed.
-/
namespace Talmud.FestivalWeekdayCarry
open Catalog

def test (o l w r : Nat) := 4*o+5*l=7*w+r ∧ r<7

theorem criterion (o l w r : Nat) (q : test o l w r) :
    test (o+1) (l+2) (w+2) r ∧ ¬test (o+2) (l+1) (w+2) r := by
  simp [test] at * <;> grind

theorem boundary (o l w r : Nat) (q : test (o+1) l w r) :
    test o (l+1) (w+1) 0 ↔ r=6 := by
  simp [test] at * <;> grind

end Talmud.FestivalWeekdayCarry
