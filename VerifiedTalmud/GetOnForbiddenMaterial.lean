import VerifiedTalmud.Catalog
/-! 20a:10–11. The first flag marks writing on an item forbidden for benefit, the second Rebbi’s ruling that it is valid. Levi taught it in the name of the many and was praised. The flags mark writing on a tablet or notebook and writing engraved on stone. A writ on a tablet frees him; one on a stone does not. -/
namespace Talmud.GetOnForbiddenMaterial
open Catalog

def paragraph10 : List String := ["תניא", "רבי", "אומר", "כתבו", "על", "איסורי", "הנאה", "כשר", "נפק", "לוי", "דרשה", "משמיה", "דרבי", "ולא", "קלסוה", "משמיה", "דרבים", "וקלסוה", "אלמא", "הלכתא", "כותיה"]
def paragraph11 : List String := ["תנו", "רבנן", "וכתב", "ולא", "חקק", "למימרא", "דחקיקה", "לאו", "כתיבה", "היא", "ורמינהו", "עבד", "שיצא", "בכתב", "שעל", "גבי", "טבלא", "ופינקס", "יצא", "לחירות", "אבל", "לא", "בכתב", "שעל", "גבי", "כיפא", "ואנדוכתרי"]

def words : List String := paragraph10 ++ paragraph11
abbrev valid (onForbidden rabbiRuling : Bool) : Bool := !onForbidden || rabbiRuling
abbrev freed (onTablet onStone : Bool) : Bool := onTablet && !onStone

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["תניא", "רבי", "אומר"]) else
  if p = «levi-b-sisi» then decide ((words.drop 8).take 3 = ["נפק", "לוי", "דרשה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 15).take 6 = ["משמיה", "דרבים", "וקלסוה", "אלמא", "הלכתא", "כותיה"]) ∧
    (valid true true = true ∧ valid false r = true ∧ valid true false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 32).take 9 = ["עבד", "שיצא", "בכתב", "שעל", "גבי", "טבלא", "ופינקס", "יצא", "לחירות"]) ∧
    (freed true false = true ∧ freed t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.GetOnForbiddenMaterial
