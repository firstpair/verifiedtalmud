import VerifiedTalmud.Catalog
/-! 31b:17–20. The flags mark that he was judged in Babylonia and that he complied. They told Mar Ukva to judge him; if he complies, well, and if not, send him to Tiberias. The flags mark a case of fines and judges ordained in the Land. Rav Ashi: it was a case of fines, which Babylonian courts do not judge; the letter was written to honor Mar Ukva. -/
namespace Talmud.MarUkvaAndTheFinesCase
open Catalog

def paragraph17 : List String := ["שלחו", "ליה", "למר", "עוקבא", "לדזיו", "ליה", "כבר", "בתיה", "שלם", "עוקבן", "הבבלי", "קבל", "קדמנא", "ירמיה", "אחי", "העביר", "עלי", "את", "הדרך", "ואמרו", "לו", "השיאוהו", "ויראה", "פנינו", "בטבריא"]
def paragraph18 : List String := ["הא", "גופא", "קשיא", "אמרת", "אמרו", "לו", "אלמא", "דיינוה", "אתון", "השיאוהו", "ויראה", "פנינו", "בטבריא", "אלמא", "שדרוהו", "הכא"]
def paragraph19 : List String := ["אלא", "הכי", "קאמרי", "אמרו", "ליה", "דיינו", "אתון", "אי", "ציית", "ציית", "ואי", "לא", "השיאוהו", "ויראה", "פנינו", "בטבריא"]
def paragraph20 : List String := ["רב", "אשי", "אמר", "דיני", "קנסות", "הוה", "ובבבל", "לא", "דיינו", "דיני", "קנסות", "והא", "דשלחו", "ליה", "הכי", "כדי", "לחלוק", "כבוד", "למר", "עוקבא:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev mustComeToTiberias (judgedThere complied : Bool) : Bool := judgedThere && !complied
abbrev babylonMayJudge (finesCase ordained : Bool) : Bool := !finesCase || ordained

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 57).take 2 = ["רב", "אשי"]) else
  if p = «mar-ukva» then decide ((words.drop 3).take 1 = ["עוקבא"]) else
  false

theorem textualCase (j c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 48).take 9 = ["אי", "ציית", "ציית", "ואי", "לא", "השיאוהו", "ויראה", "פנינו", "בטבריא"]) ∧
    (mustComeToTiberias j c = true → c = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 60).take 8 = ["דיני", "קנסות", "הוה", "ובבבל", "לא", "דיינו", "דיני", "קנסות"]) ∧
    (babylonMayJudge true false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MarUkvaAndTheFinesCase
