import VerifiedTalmud.Catalog
/-! 35b:27–28. Compare the partner, nights and childbirth during ziva readings before their respective objects. Count consecutive clean days for the woman giving birth during ziva under the single-source reading. -/
namespace Talmud.RepeatedInclusionAndSevenCleanDays
open Catalog

def paragraph27 : List String := ["תא", "שמע", "(ויקרא", "יב,", "ב)", "דותה", "תטמא", "לרבות", "את", "בועלה"]
def paragraph28 : List String := ["דותה", "תטמא", "לרבות", "הלילות", "דותה", "תטמא", "לרבות", "היולדת", "בזוב", "שצריכה", "שתשב", "שבעה", "ימים", "נקיים", "בשלמא", "לרב", "דאמר", "מעין", "אחד", "הוא", "משום", "הכי", "בעיא", "שבעה", "ימים", "נקיים"]

def words : List String := paragraph27 ++ paragraph28
abbrev formula := (paragraph27.drop 5).take 3
abbrev sufficient (clean : Nat) := 7 ≤ clean

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 25).take 1 = ["לרב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 5).take 5 = ["דותה", "תטמא", "לרבות", "את", "בועלה"] ∧
     (words.drop 10).take 4 = ["דותה", "תטמא", "לרבות", "הלילות"] ∧
     (words.drop 14).take 5 = ["דותה", "תטמא", "לרבות", "היולדת", "בזוב"]) ∧
    (formula = ["דותה","תטמא","לרבות"] ∧ paragraph28.take 3 = formula ∧ (paragraph28.drop 4).take 3 = formula) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 24).take 12 = ["בשלמא", "לרב", "דאמר", "מעין", "אחד", "הוא", "משום", "הכי", "בעיא", "שבעה", "ימים", "נקיים"]) ∧
    ((¬ sufficient n ∧ sufficient (n+1)) ↔ n = 6) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient; omega

end Talmud.RepeatedInclusionAndSevenCleanDays
