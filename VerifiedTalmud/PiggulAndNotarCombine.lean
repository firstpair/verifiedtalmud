import VerifiedTalmud.Catalog
/-! 17b:8–9. Following Shmuel, the Mishnah concerns impurity of the hands, which is rabbinic. The flag marks impurity of the hands; otherwise the matter is eating, supported from Rabbi Eliezer’s teaching. -/
namespace Talmud.PiggulAndNotarCombine
open Catalog

def paragraph8 : List String := ["מתני׳", "הפיגול", "והנותר", "אין", "מצטרפין", "מפני", "שהן", "שני", "שמות", "השרץ", "והנבלה", "וכן", "הנבלה", "ובשר", "המת", "אין", "מצטרפין", "זה", "עם", "זה", "לטמא", "אפילו", "בקל", "שבשניהן"]
def paragraph9 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "שמואל", "לא", "שנו", "אלא", "לטומאת", "הידים", "דמדרבנן", "היא", "אבל", "לענין", "אכילה", "מצטרפין", "דתניא", "ר'", "אליעזר", "אומר", "(שמות", "כט,", "לד)", "לא", "יאכל", "כי", "קדש", "הוא", "כל", "שבקדש", "פסול", "בא", "הכתוב", "ליתן", "לא", "תעשה", "על", "אכילתו"]

def words : List String := paragraph8 ++ paragraph9
abbrev combine (handsImpurity : Bool) := !handsImpurity

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 26).take 6 = ["רב", "יהודה", "אמר", "שמואל", "לא", "שנו"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 28).take 4 = ["אמר", "שמואל", "לא", "שנו"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 42).take 3 = ["ר'", "אליעזר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 8 = ["הפיגול", "והנותר", "אין", "מצטרפין", "מפני", "שהן", "שני", "שמות"]) ∧
    (combine true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 37).take 4 = ["אבל", "לענין", "אכילה", "מצטרפין"]) ∧
    (combine h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PiggulAndNotarCombine
