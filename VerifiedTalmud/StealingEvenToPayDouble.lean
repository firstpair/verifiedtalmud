import VerifiedTalmud.Catalog
/-! 61b:1–2. The prohibition “nor rob him” is written in the passage on the hired laborer, so withholding wages counts as robbery. The first argument is the wage owed, the second what was paid: any shortfall is withholding, full payment is not. The baraita forbids stealing even in order to vex the owner or in order to pay him the double payment. The first flag marks taking the property, the second an intention only to vex or to benefit the owner: once property is taken, the intention does not matter. -/
namespace Talmud.StealingEvenToPayDouble
open Catalog

def paragraph1 : List String := ["ובעניינא", "דשכיר", "כתיב"]
def paragraph2 : List String := ["(ויקרא", "יט,", "יא)", "לא", "תגנובו", "דכתב", "רחמנא", "למה", "לי", "לכדתניא", "(שמות", "כ,", "יב)", "לא", "תגנוב", "על", "מנת", "למיקט", "לא", "תגנוב", "על", "מנת", "לשלם", "תשלומי", "כפל"]

def words : List String := paragraph1 ++ paragraph2
abbrev withholds (owed paid : Nat) : Bool := decide (paid < owed)
abbrev theftForbidden (takes toVex : Bool) : Bool := takes

theorem textualCase  :
    ((words.drop 0).take 3 = ["ובעניינא", "דשכיר", "כתיב"]) ∧
    (withholds 10 9 = true ∧ withholds 10 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    ((words.drop 21).take 7 = ["לא", "תגנוב", "על", "מנת", "לשלם", "תשלומי", "כפל"]) ∧
    (theftForbidden true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.StealingEvenToPayDouble
