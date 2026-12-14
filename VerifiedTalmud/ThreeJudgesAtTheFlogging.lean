import VerifiedTalmud.Catalog
/-! 11a:4–5. One reads the verses, one counts and one orders the blows. Rabbi Yitzḥak, who cites it, is not linked; Rav Ashi explains the word differently. The first flag marks the woman being flogged. Rava derives the link from the verse. -/
namespace Talmud.ThreeJudgesAtTheFlogging
open Catalog

def paragraph4 : List String := ["ומנין", "דהדין", "בקורת", "לישנא", "דמלקות", "הוא", "א\"ר", "יצחק", "תהא", "בקראי", "כדתניא", "גדול", "הדיינין", "מקרא", "שני", "מונה", "שלישי", "אומר", "הכהו", "רב", "אשי", "אומר", "בביקור", "תהיה", "כדתנן", "אין", "אומדין", "אותו", "אלא", "מכות", "הראוין", "להשתלש"]
def paragraph5 : List String := ["ת\"ר", "בזמן", "שהאשה", "לוקה", "האיש", "מביא", "קרבן", "אין", "האשה", "לוקה", "אין", "האיש", "מביא", "קרבן", "מנלן", "אמר", "רבא", "דכתיב", "(ויקרא", "יט,", "כ)", "ואיש", "כי", "ישכב", "את", "אשה", "שכבת", "זרע", "והיא", "שפחה", "נחרפת", "לאיש", "והפדה", "לא", "נפדתה", "או", "חופשה", "לא", "נתן", "לה"]

def words : List String := paragraph4 ++ paragraph5
abbrev manBringsOffering (womanFlogged manLay : Bool) := womanFlogged && manLay

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 19).take 3 = ["רב", "אשי", "אומר"]) else
  if p = «rava» then decide ((words.drop 47).take 3 = ["אמר", "רבא", "דכתיב"]) else
  false

theorem textualCase (r c o : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 8 = ["גדול", "הדיינין", "מקרא", "שני", "מונה", "שלישי", "אומר", "הכהו"]) ∧
    (r = 1 → c = 1 → o = 1 → r + c + o = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 6 = ["בזמן", "שהאשה", "לוקה", "האיש", "מביא", "קרבן"]) ∧
    (manBringsOffering w true = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ThreeJudgesAtTheFlogging
