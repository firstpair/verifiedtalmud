import VerifiedTalmud.Catalog
/-! 100b:25–27. The first flag marks a minor who refused her husband, the second a woman who left with a bill of divorce. Shmuel rules that one who refuses has no marriage contract while one divorced with a bill has one. A woman who refused need not wait the three months required of a divorcée before remarrying; the flag marks refusal. -/
namespace Talmud.RefuserWithoutWaitingPeriod
open Catalog

def paragraph25 : List String := ["ואזדא", "שמואל", "לטעמיה", "דאמר", "שמואל", "ממאנת", "אין", "לה", "כתובה", "יוצאה", "בגט", "יש", "לה", "כתובה"]
def paragraph26 : List String := ["ממאנת", "לא", "פסלה", "מן", "האחין", "ולא", "פסלה", "מן", "הכהונה", "יוצאה", "בגט", "פסלה", "מן", "האחין", "ופסלה", "מן", "הכהונה"]
def paragraph27 : List String := ["ממאנת", "אינה", "צריכה", "להמתין", "שלשה", "חדשים"]

def words : List String := paragraph25 ++ paragraph26 ++ paragraph27
abbrev ketuba (refused divorced : Bool) := divorced && !refused
abbrev waitMonths (refused : Bool) : Nat := if refused then 0 else 3

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 2 = ["דאמר", "שמואל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 9 = ["ממאנת", "אין", "לה", "כתובה", "יוצאה", "בגט", "יש", "לה", "כתובה"]) ∧
    (ketuba true false = false ∧ ketuba false true = true ∧ ketuba true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 31).take 6 = ["ממאנת", "אינה", "צריכה", "להמתין", "שלשה", "חדשים"]) ∧
    (waitMonths true = 0 ∧ waitMonths false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RefuserWithoutWaitingPeriod
