import VerifiedTalmud.Catalog
/-! 63a:20–21. The first exposition bars eating before the life of the animal departs. The second concerns the sacrificial bowl. Compare the separate triggering conditions as logical predicates. The flags are independent for this comparison, without asserting all combinations occur. -/
namespace Talmud.BloodTwoWaitingRules
open Catalog

def paragraph20 : List String := ["דתניא", "מנין", "לאוכל", "מן", "הבהמה", "קודם", "שתצא", "נפשה", "שהוא", "בלא", "תעשה", "תלמוד", "לומר", "(ויקרא", "יט,", "כו)", "לא", "תאכלו", "על", "הדם"]
def paragraph21 : List String := ["דבר", "אחר", "לא", "תאכלו", "על", "הדם", "לא", "תאכלו", "בשר", "ועדיין", "דם", "במזרק"]

def words : List String := paragraph20 ++ paragraph21
inductive Reading where
  | animal | offering
  deriving DecidableEq
def barred (r : Reading) (alive bloodInBowl : Bool) :=
  match r with
  | .animal => alive
  | .offering => bloodInBowl

theorem textualCase  :
    ((words.drop 2).take 6 = ["לאוכל", "מן", "הבהמה", "קודם", "שתצא", "נפשה"] ∧
     (words.drop 16).take 4 = ["לא", "תאכלו", "על", "הדם"]) ∧
    (barred .animal true false = true ∧ barred .offering true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (alive bowl : Bool) :
    ((words.drop 20).take 12 = ["דבר", "אחר", "לא", "תאכלו", "על", "הדם", "לא", "תאכלו", "בשר", "ועדיין", "דם", "במזרק"]) ∧
    (barred .animal alive bowl = barred .offering alive bowl ↔ alive = bowl) := by
  refine ⟨by decide, ?_⟩
  cases alive <;> cases bowl <;> decide

end Talmud.BloodTwoWaitingRules
