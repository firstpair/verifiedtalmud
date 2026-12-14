import VerifiedTalmud.Catalog
/-! 32a:29–30. The first flag marks a student, the second that the master conceded to him. Both conditions of the saying are required. -/
namespace Talmud.MasterConcedes
open Catalog

def paragraph29 : List String := ["אמר", "ר'", "יוחנן", "מנין", "שחזר", "הקדוש", "ברוך", "הוא", "והודה", "לו", "למשה", "שנאמר", "(במדבר", "יד,", "כ)", "ויאמר", "ה'", "סלחתי", "כדברך", "תני", "דבי", "רבי", "ישמעאל", "כדבריך", "עתידים", "אוה\"ע", "לומר", "כן"]
def paragraph30 : List String := ["אשרי", "תלמיד", "שרבו", "מודה", "לו"]

def words : List String := paragraph29 ++ paragraph30
abbrev fortunate (student conceded : Bool) := student && conceded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «moses» then decide ((words.drop 10).take 1 = ["למשה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 22).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 7 = ["שחזר", "הקדוש", "ברוך", "הוא", "והודה", "לו", "למשה"]) ∧
    (fortunate true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 28).take 5 = ["אשרי", "תלמיד", "שרבו", "מודה", "לו"]) ∧
    (fortunate s c = true ↔ s = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.MasterConcedes
