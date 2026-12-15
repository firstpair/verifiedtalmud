import VerifiedTalmud.Catalog
/-! 42a:9–10. Restrict attention to these two foods and include a blessing’s own food in its scope. Count one reciter per seated diner and one for the reclining group, assuming a nonempty gathering. -/
namespace Talmud.BreadAndRelishAtARecliningMeal
open Catalog

def paragraph9 : List String := ["מתני׳", "ברך", "על", "היין", "שלפני", "המזון", "פטר", "את", "היין", "שלאחר", "המזון", "ברך", "על", "הפרפרת", "שלפני", "המזון", "פטר", "את", "הפרפרת", "שלאחר", "המזון", "ברך", "על", "הפת", "פטר", "את", "הפרפרת", "על", "הפרפרת", "לא", "פטר", "את", "הפת", "בש\"א", "אף", "לא", "מעשה", "קדרה"]
def paragraph10 : List String := ["היו", "יושבין", "כל", "אחד", "מברך", "לעצמו", "הסבו", "אחד", "מברך", "לכולן"]

def words : List String := paragraph9 ++ paragraph10
abbrev covers78 (fromBread toBread : Bool) := fromBread || !toBread
abbrev reciters78 (recline : Bool) (diners : Nat) := if recline then 1 else diners

theorem textualCase (a b : Bool) :
    ((words.drop 21).take 12 = ["ברך", "על", "הפת", "פטר", "את", "הפרפרת", "על", "הפרפרת", "לא", "פטר", "את", "הפת"]) ∧
    (covers78 a b = false ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (n : Nat) :
    ((words.drop 38).take 10 = ["היו", "יושבין", "כל", "אחד", "מברך", "לעצמו", "הסבו", "אחד", "מברך", "לכולן"]) ∧
    (0 < n → (reciters78 true n < reciters78 false n ↔ 2 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  simp only [reciters78, Bool.false_eq_true, ↓reduceIte]; omega

end Talmud.BreadAndRelishAtARecliningMeal
