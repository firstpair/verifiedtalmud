import VerifiedTalmud.Catalog
/-! 23a:1–4. Before and after. Fears loss. -/
namespace Talmud.RavinaBeforeAndAfter
open Catalog

def paragraph1 : List String := ["רבינא", "אמר", "לא", "קשיא", "הא", "לכתחלה", "הא", "דיעבד"]
def paragraph2 : List String := ["ומנא", "תימרא", "דשאני", "בין", "לכתחלה", "בין", "לדיעבד", "דתנן", "לא", "תתייחד", "אשה", "עמהם", "מפני", "שחשודין", "על", "העריות", "ורמינהו", "האשה", "שנחבשה", "בידי", "עובדי", "כוכבים", "ע\"י", "ממון", "מותרת", "לבעלה", "ע\"י", "נפשות", "אסורה", "לבעלה"]
def paragraph3 : List String := ["אלא", "לאו", "ש\"מ", "שאני", "לן", "בין", "לכתחלה", "לדיעבד", "ממאי", "דלמא", "לעולם", "אימא", "לך", "אפילו", "דיעבד", "נמי", "לא", "והכא", "היינו", "טעמא", "דמתיירא", "משום", "הפסד", "ממונו"]
def paragraph4 : List String := ["תדע", "דקתני", "סיפא", "ע\"י", "נפשות", "אסורה", "לבעלה", "ותו", "לא", "מידי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev distinct5239 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 4).take 4 = ["הא", "לכתחלה", "הא", "דיעבד"]) ∧
    (distinct5239 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 58).take 4 = ["דמתיירא", "משום", "הפסד", "ממונו"]) ∧
    (distinct5239 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavinaBeforeAndAfter
