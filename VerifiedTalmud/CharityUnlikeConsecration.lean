import VerifiedTalmud.Catalog
/-! 6a:13–14. A true flag denotes consecrated property and a false flag charity. The teaching is cited in support of Rava. The same flag distinguishes consecrated property from charity. -/
namespace Talmud.CharityUnlikeConsecration
open Catalog

def paragraph13 : List String := ["תניא", "כוותיה", "דרבא", "נדר", "צדקה", "ואין", "הקדש", "צדקה", "מאי", "קאמר", "לא", "נדר", "ולא", "הקדש", "צדקה"]
def paragraph14 : List String := ["אלא", "לאו", "הכי", "קאמר", "צדקה", "הרי", "היא", "{דברים", "כג", "}", "בבל", "תאחר", "ואינה", "כהקדש", "דאילו", "הקדש", "אסור", "לאשתמושי", "ביה", "ואילו", "צדקה", "שרי", "לאשתמושי", "ביה"]

def words : List String := paragraph13 ++ paragraph14
abbrev delayBan (_consecrated : Bool) := true
abbrev mayUse (consecrated : Bool) := !consecrated

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["כוותיה", "דרבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 5 = ["נדר", "צדקה", "ואין", "הקדש", "צדקה"]) ∧
    (delayBan c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 30).take 9 = ["הקדש", "אסור", "לאשתמושי", "ביה", "ואילו", "צדקה", "שרי", "לאשתמושי", "ביה"]) ∧
    (mayUse c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CharityUnlikeConsecration
