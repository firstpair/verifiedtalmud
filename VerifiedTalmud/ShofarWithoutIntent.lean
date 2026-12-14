import VerifiedTalmud.Catalog
/-! 28b:1–2. The first flag marks performing the act, the second intending to fulfil the mitzva. Rava holds that mitzvot do not require intent, so one who merely blew the shofar has fulfilled it. The flags are as before. The mishna says one reading the Torah when the time for Shema came fulfils it only if he directed his heart; read as intent to fulfil, it would contradict Rava. -/
namespace Talmud.ShofarWithoutIntent
open Catalog

def paragraph1 : List String := ["אבל", "הכא", "(ויקרא", "כג,", "כד)", "זכרון", "תרועה", "כתיב", "והאי", "מתעסק", "בעלמא", "הוא", "קמ\"ל", "אלמא", "קסבר", "רבא", "מצות", "אין", "צריכות", "כוונה"]
def paragraph2 : List String := ["איתיביה", "היה", "קורא", "בתורה", "והגיע", "זמן", "המקרא", "אם", "כוון", "לבו", "יצא", "ואם", "לאו", "לא", "יצא", "מאי", "לאו", "כוון", "לבו", "לצאת"]

def words : List String := paragraph1 ++ paragraph2
abbrev ravaFulfils (performed _intent : Bool) := performed
abbrev mishnaFulfils (performed intent : Bool) := performed && intent

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 2 = ["קסבר", "רבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 4 = ["מצות", "אין", "צריכות", "כוונה"]) ∧
    (ravaFulfils true i = true ∧ ravaFulfils false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 27).take 8 = ["אם", "כוון", "לבו", "יצא", "ואם", "לאו", "לא", "יצא"]) ∧
    (mishnaFulfils true true = true ∧ mishnaFulfils true false = false ∧ mishnaFulfils false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ShofarWithoutIntent
