import VerifiedTalmud.Catalog
/-! 24a:3–6. Count the introduction of the paired case as a second, independent editorial reason. The women’s case raises concern about reciprocal favors. The men’s case introduces Yehuda’s dispute with the Sages. -/
namespace Talmud.WhyRepeatReciprocalTestimony
open Catalog

def paragraph3 : List String := ["נשביתי", "וטהורה", "אני", "למה", "לי", "משום", "דקא", "בעי", "למיתני", "ואם", "משנשאת", "באו", "עדים", "הרי", "זו", "לא", "תצא"]
def paragraph4 : List String := ["הניחא", "למאן", "דמתני", "לה", "אסיפא", "אלא", "למאן", "דמתני", "לה", "ארישא", "מאי", "איכא", "למימר", "משום", "דקא", "בעי", "למיתני", "שתי", "נשים", "שנשבו"]
def paragraph5 : List String := ["ושתי", "נשים", "שנשבו", "למה", "לי", "מהו", "דתימא", "ניחוש", "לגומלין", "קמשמע", "לן"]
def paragraph6 : List String := ["וכן", "שני", "אנשים", "למה", "לי", "משום", "דקא", "בעי", "למיתני", "פלוגתא", "דרבי", "יהודה", "ורבנן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev needCaptivity (laterWitnesses pairFollows : Bool) := laterWitnesses || pairFollows
abbrev reason (men : Bool) := if men then "dispute" else "reciprocity"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 58).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 8 = ["ואם", "משנשאת", "באו", "עדים", "הרי", "זו", "לא", "תצא"] ∧
     (words.drop 22).take 8 = ["אלא", "למאן", "דמתני", "לה", "ארישא", "מאי", "איכא", "למימר"] ∧
     (words.drop 30).take 7 = ["משום", "דקא", "בעי", "למיתני", "שתי", "נשים", "שנשבו"]) ∧
    (needCaptivity w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 37).take 11 = ["ושתי", "נשים", "שנשבו", "למה", "לי", "מהו", "דתימא", "ניחוש", "לגומלין", "קמשמע", "לן"] ∧
     (words.drop 48).take 13 = ["וכן", "שני", "אנשים", "למה", "לי", "משום", "דקא", "בעי", "למיתני", "פלוגתא", "דרבי", "יהודה", "ורבנן"]) ∧
    (reason false ≠ reason true ∧ reason true = "dispute") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyRepeatReciprocalTestimony
