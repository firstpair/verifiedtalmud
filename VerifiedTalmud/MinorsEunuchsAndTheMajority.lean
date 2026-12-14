import VerifiedTalmud.Catalog
/-! 19b:10–12. A boy may turn out a eunuch and a girl incapable of bearing, so they might meet a forbidden relative; with his concern (second flag) they may not. Follow the majority: most minors are not eunuchs; without Rabbi Meir’s concern the result follows the majority rule (first flag). -/
namespace Talmud.MinorsEunuchsAndTheMajority
open Catalog

def paragraph10 : List String := ["והא", "קטן", "וקטנה", "דרובא", "דליתיה", "קמן", "וקאזלי", "רבנן", "בתר", "רובא", "דתנן", "קטן", "וקטנה", "לא", "חולצין", "ולא", "מייבמין", "דברי", "רבי", "מאיר", "אמרו", "לו", "יפה", "אמרת", "שאין", "חולצין", "איש", "כתוב", "בפרשה", "ומקשינן", "אשה", "לאיש"]
def paragraph11 : List String := ["מה", "טעם", "אין", "מייבמין", "אמר", "להם", "קטן", "שמא", "ימצא", "סריס", "קטנה", "שמא", "תמצא", "איילונית", "ונמצאו", "פוגעין", "בערוה"]
def paragraph12 : List String := ["ורבנן", "זיל", "בתר", "רובא", "קטנים", "ורוב", "קטנים", "לאו", "סריסים", "נינהו", "זיל", "בתר", "קטנות", "ורוב", "קטנות", "לאו", "איילונית", "נינהו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev minorsMayYibum (followMajority meirConcern : Bool) := followMajority && !meirConcern

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 17).take 3 = ["דברי", "רבי", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 38).take 4 = ["קטן", "שמא", "ימצא", "סריס"]) ∧
    (minorsMayYibum m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 54).take 5 = ["ורוב", "קטנים", "לאו", "סריסים", "נינהו"]) ∧
    (minorsMayYibum f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MinorsEunuchsAndTheMajority
