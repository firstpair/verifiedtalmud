import VerifiedTalmud.Catalog
/-! 78b:14–17. Extract the refrain from three consecutive investigations. No inference that failure to find proves absence. -/
namespace Talmud.DavidFamineTests
open Catalog

def first : List String := ["בדקו", "ולא", "מצאו"]
def second : List String := ["בדקו", "ולא", "מצאו"]
def third : List String := ["בדקו", "ולא", "מצאו"]

inductive Inquiry where | worship | misconduct | pledges | personal deriving DecidableEq
def nextInquiry (p : Person) (x y z : List String) : Option Inquiry :=
  if p ≠ «king-david» then none
  else if x ≠ ["בדקו","ולא","מצאו"] then some .worship
  else if y ≠ x then some .misconduct
  else if z ≠ x then some .pledges
  else some .personal
theorem three : nextInquiry «king-david» first second third = some .personal := by decide
theorem required (x y z : List String) :
    nextInquiry «king-david» x y z = some .personal ↔ x = ["בדקו","ולא","מצאו"] ∧ y = x ∧ z = x := by
  unfold nextInquiry; grind
theorem lastStep : nextInquiry «king-david» first second [] = some .pledges ∧
    nextInquiry «king-david» first second third ≠ some .pledges := by decide

end Talmud.DavidFamineTests
