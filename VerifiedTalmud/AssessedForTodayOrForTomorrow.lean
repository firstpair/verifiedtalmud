import VerifiedTalmud.Catalog
/-! 22b:6. The flags mark that the assessment was for that day and that he is still weak. Rav Sheshet: the mishna speaks of an assessment for that day, and then he is exempt. Same flags. An assessment for the next day or later does not exempt him. -/
namespace Talmud.AssessedForTodayOrForTomorrow
open Catalog

def words : List String := ["אמר", "רב", "ששת", "לא", "קשיא", "הא", "דאמדוהו", "ליומי", "הא", "דאמדוהו", "למחר", "וליומא", "אוחרא:"]

abbrev exemptFromRest (assessedForToday stillWeak : Bool) : Bool := assessedForToday

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 5).take 3 = ["הא", "דאמדוהו", "ליומי"]) ∧
    (exemptFromRest true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 8).take 5 = ["הא", "דאמדוהו", "למחר", "וליומא", "אוחרא:"]) ∧
    (exemptFromRest false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AssessedForTodayOrForTomorrow
