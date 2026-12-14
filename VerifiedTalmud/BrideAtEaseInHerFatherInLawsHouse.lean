import VerifiedTalmud.Catalog
/-! 71b:14–15. The flags mark a bride in her father-in-law’s house and one found complete. Such a bride is eager to go and tell her praise at her father’s house. Israel will be like a bride in her father-in-law’s house, at ease with her husband, not like a bride still in her father’s house. -/
namespace Talmud.BrideAtEaseInHerFatherInLawsHouse
open Catalog

def paragraph14 : List String := ["(שיר", "השירים", "ח,", "י)", "אז", "הייתי", "בעיניו", "כמוצאת", "שלום", "אמר", "רבי", "יוחנן", "ככלה", "שנמצאת", "שלמה", "בבית", "חמיה", "ורדופה", "לילך", "ולהגיד", "שבחה", "בבית", "אביה"]
def paragraph15 : List String := ["(הושע", "ב,", "יח)", "והיה", "ביום", "ההוא", "נאום", "ה'", "תקראי", "אישי", "ולא", "תקראי", "לי", "עוד", "בעלי", "אמר", "רבי", "יוחנן", "ככלה", "בבית", "חמיה", "ולא", "ככלה", "בבית", "אביה:"]

def words : List String := paragraph14 ++ paragraph15
abbrev atEase (inHusbandsHome foundComplete : Bool) := inHusbandsHome && foundComplete

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 5 = ["ככלה", "שנמצאת", "שלמה", "בבית", "חמיה"]) ∧
    (atEase true true = true ∧ atEase false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 41).take 6 = ["ככלה", "בבית", "חמיה", "ולא", "ככלה", "בבית"]) ∧
    (atEase false w = false ∧ atEase true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BrideAtEaseInHerFatherInLawsHouse
