import VerifiedTalmud.Catalog
/-! 5a:9–11. Use elapsed days. A finite endpoint is the feature relevant to severance, without implying that the divorce must wait until that day. Both require severance. Track only the derivation from the contrast between karet and keritut. -/
namespace Talmud.SeveranceAndAnEndToTheCondition
open Catalog

def paragraph9 : List String := ["ורבנן", "האי", "כריתות", "מאי", "עבדי", "ליה", "מיבעי", "ליה", "לדבר", "הכורת", "בינו", "לבינה"]
def paragraph10 : List String := ["כדתניא", "הרי", "זה", "גיטיך", "ע\"מ", "שלא", "תשתי", "יין", "על", "מנת", "שלא", "תלכי", "לבית", "אביך", "לעולם", "אין", "זה", "כריתות", "כל", "שלשים", "יום", "הרי", "זה", "כריתות"]
def paragraph11 : List String := ["ורבי", "יוסי", "הגלילי", "מכרת", "כריתות", "קא", "נפקא", "ליה", "ורבנן", "כרת", "כריתות", "לא", "משמע", "להו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev endsBy (limit : Option Nat) (day : Nat) := match limit with
  | none => False
  | some n => n ≤ day
abbrev derivesExtra (galilean : Bool) := galilean

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 36).take 3 = ["ורבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 8).take 4 = ["לדבר", "הכורת", "בינו", "לבינה"] ∧
     (words.drop 26).take 10 = ["לעולם", "אין", "זה", "כריתות", "כל", "שלשים", "יום", "הרי", "זה", "כריתות"]) ∧
    ((endsBy (some 30) n ∧ ¬ endsBy none n) ↔ 30 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [endsBy]

theorem consequence (g : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 36).take 8 = ["ורבי", "יוסי", "הגלילי", "מכרת", "כריתות", "קא", "נפקא", "ליה"] ∧
     (words.drop 44).take 6 = ["ורבנן", "כרת", "כריתות", "לא", "משמע", "להו"]) ∧
    (derivesExtra g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SeveranceAndAnEndToTheCondition
