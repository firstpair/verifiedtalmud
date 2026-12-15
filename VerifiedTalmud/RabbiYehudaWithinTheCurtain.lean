import VerifiedTalmud.Catalog
/-! 27b:10–11. The first flag says the place is in the Sanctuary, the second that the reading follows the Rabbis. For them the whole Sanctuary is called holy. 2 stands for death at the hand of Heaven, 1 for a prohibition only, 0 for neither. For Rabbi Yehuda, coming before the Ark cover is punished by death; within the Curtain is a prohibition. -/
namespace Talmud.RabbiYehudaWithinTheCurtain
open Catalog

def paragraph10 : List String := ["ור'", "יהודה", "אי", "כתב", "רחמנא", "אל", "הקודש", "ולא", "כתב", "מבית", "לפרכת", "הוה", "אמינא", "מאי", "קודש", "מבית", "לפרכת", "אבל", "היכל", "לאו", "נמי", "לא", "ורבנן", "ההוא", "לא", "מצית", "אמרת", "דהיכל", "כולו", "איקרי", "קודש", "שנאמר", "(שמות", "כו,", "לג)", "והבדילה", "הפרכת", "לכם", "בין", "הקודש", "ובין", "קדש", "הקדשים"]
def paragraph11 : List String := ["ורבי", "יהודה", "מ\"ט", "אי", "ס\"ד", "כדקא", "אמרי", "רבנן", "לכתוב", "רחמנא", "אל", "הקודש", "ומבית", "לפרכת", "ולא", "בעי", "אל", "פני", "הכפרת", "ואנא", "אמינא", "מבית", "לפרוכת", "במיתה", "אל", "פני", "הכפרת", "מיבעיא", "אל", "פני", "הכפרת", "דכתב", "רחמנא", "למה", "לי", "ש\"מ", "אל", "פני", "הכפרת", "במיתה", "מבית", "לפרכת", "באזהרה"]

def words : List String := paragraph10 ++ paragraph11
abbrev holyPlace (inSanctuary rabbis : Bool) : Bool := inSanctuary && rabbis
abbrev penalty (beforeCover withinCurtain : Bool) : Nat := if beforeCover then 2 else if withinCurtain then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 43).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 4 = ["דהיכל", "כולו", "איקרי", "קודש"]) ∧
    (holyPlace h true = h ∧ holyPlace h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 79).take 7 = ["אל", "פני", "הכפרת", "במיתה", "מבית", "לפרכת", "באזהרה"]) ∧
    (penalty true true = 2 ∧ penalty false true = 1 ∧ penalty false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiYehudaWithinTheCurtain
