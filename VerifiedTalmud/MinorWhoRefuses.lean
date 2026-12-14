import VerifiedTalmud.Catalog
/-! 100b:23–24. The first flag marks one who refuses, the other case being a minor who leaves with a bill of divorce. The second flag marks Shmuel’s version. Only the one who leaves with a bill of divorce. -/
namespace Talmud.MinorWhoRefuses
open Catalog

def paragraph23 : List String := ["גמ׳", "רב", "תני", "קטנה", "יוצאה", "בגט", "אין", "לה", "כתובה", "וכל", "שכן", "ממאנת"]
def paragraph24 : List String := ["שמואל", "תני", "ממאנת", "אין", "לה", "כתובה", "אבל", "יוצאה", "בגט", "יש", "לה", "כתובה"]

def words : List String := paragraph23 ++ paragraph24
abbrev hasKetubba (refuser shmuelView : Bool) := !refuser && shmuelView

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["רב", "תני"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 2 = ["שמואל", "תני"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 9 = ["קטנה", "יוצאה", "בגט", "אין", "לה", "כתובה", "וכל", "שכן", "ממאנת"]) ∧
    (hasKetubba r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 10 = ["ממאנת", "אין", "לה", "כתובה", "אבל", "יוצאה", "בגט", "יש", "לה", "כתובה"]) ∧
    (hasKetubba r true = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MinorWhoRefuses
