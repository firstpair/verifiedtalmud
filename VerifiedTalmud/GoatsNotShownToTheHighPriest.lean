import VerifiedTalmud.Catalog
/-! 18a:11. Flags: the list of our mishna, the animal comes for sin; goats come for sin and would distress him, so our mishna leaves them out. A tanna taught that even the goats were passed before him; outside our mishna’s list they are shown. -/
namespace Talmud.GoatsNotShownToTheHighPriest
open Catalog

def words : List String := ["ערב", "יום", "הכפורים", "שחרית", "וכו'", "תנא", "אף", "השעירים", "ותנא", "דידן", "מאי", "טעמא", "לא", "תנא", "שעירים", "כיון", "דעל", "חטא", "קא", "אתו", "חלשא", "דעתיה"]

abbrev shownToHighPriest (mishnaList forSin : Bool) : Bool := !mishnaList || !forSin

theorem textualCase (a : Bool) :
    ((words.drop 15).take 7 = ["כיון", "דעל", "חטא", "קא", "אתו", "חלשא", "דעתיה"]) ∧
    (shownToHighPriest true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 5).take 3 = ["תנא", "אף", "השעירים"]) ∧
    (shownToHighPriest false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GoatsNotShownToTheHighPriest
