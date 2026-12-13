import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 2b:9-11. Rabba attributes formation to the prior day, then adds a decree for ordinary festival and Sabbath cases.
MODEL: Count the adjacent holy-day cases and comparable cases preceded by weekdays in independent observations.
-/
namespace Talmud.PreviousDayRule
open Catalog

def test (v : Person) (decree : Bool) (adjacent ordinary : Nat) := adjacent+(if v=«rabbah-b-nachmani» ∧ decree then ordinary else 0)

theorem increment (a b : Nat) :
    test «rabbah-b-nachmani» true a b-test «rabbah-b-nachmani» false a b=b := by
  simp [test] at * <;> omega

theorem recover (a b c d : Nat) (h : test «rabbah-b-nachmani» true a b=test «rabbah-b-nachmani» true c d) :
    test «rabbah-b-nachmani» false a b=test «rabbah-b-nachmani» false c d ↔ a=c ∧ b=d := by
  simp [test] at * <;> omega

end Talmud.PreviousDayRule
