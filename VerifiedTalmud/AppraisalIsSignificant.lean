import VerifiedTalmud.Catalog
/-! 62a:10–12. A deed awaiting collection is not as if collected, yet he says to tear it, teaching that fixing the debt is itself significant. Lender, borrower, guarantor and witnesses all transgress; the witnesses did nothing but fix the debt, so fixing it is significant. The mishna names four. -/
namespace Talmud.AppraisalIsSignificant
open Catalog

def paragraph10 : List String := ["מאי", "קסבר", "אי", "קסבר", "שטר", "העומד", "לגבות", "כגבוי", "דמי", "והא", "עבדו", "איסורייהו", "ואי", "לאו", "כגבוי", "דמי", "הא", "לא", "עבוד", "ולא", "כלום"]
def paragraph11 : List String := ["לעולם", "קסבר", "שטר", "העומד", "לגבות", "לאו", "כגבוי", "דמי", "והא", "קא", "משמע", "לן", "דשומא", "מילתא", "היא"]
def paragraph12 : List String := ["הכי", "נמי", "מסתברא", "דתנן", "אלו", "עוברים", "בלא", "תעשה", "המלוה", "והלוה", "הערב", "והעדים", "בשלמא", "כולהו", "עבוד", "מעשה", "אלא", "עדים", "מאי", "עבוד", "אלא", "לאו", "שמע", "מינה", "דשומא", "מילתא", "היא", "ש\"מ"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev act (deedAsCollected appraisalCounts : Bool) : String := if deedAsCollected then "return" else if appraisalCounts then "tear deed" else "nothing"
abbrev transgressors : List String := ["lender", "borrower", "guarantor", "witnesses"]

theorem textualCase (a : Bool) :
    ((words.drop 21).take 8 = ["לעולם", "קסבר", "שטר", "העומד", "לגבות", "לאו", "כגבוי", "דמי"]) ∧
    (act false true = "tear deed" ∧ act true a = "return") := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 44).take 4 = ["המלוה", "והלוה", "הערב", "והעדים"]) ∧
    (transgressors.length = 4 ∧ transgressors.getLast? = some "witnesses") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AppraisalIsSignificant
