import VerifiedTalmud.Catalog
/-! 44a:9–10. The reply treats the people as witnesses to a warning. Include an observer among those present. Represent the two classes in the order of the reply. Distributing the predicates by eligibility avoids assigning both to one subject. -/
namespace Talmud.AccompanimentAndCollectiveLanguage
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "וליטעמיך", "אם", "הוא", "חטא", "כל", "ישראל", "מה", "חטאו", "דכתיב", "(יהושע", "ז,", "כד)", "וכל", "ישראל", "עמו", "אלא", "לרדותן", "ה\"נ", "כדי", "לרדותן"]
def paragraph10 : List String := ["(יהושע", "ז,", "כה)", "וישרפו", "אותם", "באש", "ויסקלו", "אותם", "באבנים", "בתרתי", "אמר", "רבינא", "הראוי", "לשריפה", "לשריפה", "הראוי", "לסקילה", "לסקילה"]

def words : List String := paragraph9 ++ paragraph10
inductive Role where | observer | firstClass | secondClass deriving DecidableEq
open Role
abbrev assigned (r : Role) := r = firstClass ∨ r = secondClass

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 11).take 1 = ["(יהושע"]) else
  false

theorem textualCase  :
    (inPassage «joshua» = true ∧
     (words.drop 3).take 7 = ["אם", "הוא", "חטא", "כל", "ישראל", "מה", "חטאו"] ∧
     (words.drop 14).take 5 = ["וכל", "ישראל", "עמו", "אלא", "לרדותן"]) ∧
    (¬ assigned observer ∧ assigned firstClass) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Role) :
    (inPassage «joshua» = true ∧
     (words.drop 31).take 9 = ["בתרתי", "אמר", "רבינא", "הראוי", "לשריפה", "לשריפה", "הראוי", "לסקילה", "לסקילה"]) ∧
    (assigned r → ¬ (r = firstClass ∧ r = secondClass)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AccompanimentAndCollectiveLanguage
