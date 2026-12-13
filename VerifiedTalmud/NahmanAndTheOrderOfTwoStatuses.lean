import VerifiedTalmud.Catalog
/-! 19a:2. In the reading attributed here to Rabbi Eliezer the proposed later status is fixed. Only the earlier status varies. Among these two histories the result identifies the earlier one. Because the proposed second status is the same in both examples, no classifier using only that final status can reproduce both decisions. -/
namespace Talmud.NahmanAndTheOrderOfTwoStatuses
open Catalog

def words : List String := ["ולרב", "נחמן", "בר", "יצחק", "דאמר", "אפילו", "לרבי", "יוסי", "ברבי", "יהודה", "מעות", "הראשונות", "לקידושין", "ניתנו", "במאי", "מוקים", "לה", "מוקים", "לה", "כרבי", "אליעזר", "דאמר", "לשפחות", "אחר", "שפחות", "הוא", "דלא", "מצי", "מזבין", "לה", "אבל", "לשפחות", "אחר", "אישות", "מצי", "מזבין", "לה"]

inductive Status where
 | service | marriage
 deriving DecidableEq
def allowed (previous : Status) := previous == .marriage

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 4 = ["ולרב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 6).take 4 = ["לרבי", "יוסי", "ברבי", "יהודה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 19).take 2 = ["כרבי", "אליעזר"]) else
  false

theorem textualCase (x y : Status) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 22).take 8 = ["לשפחות", "אחר", "שפחות", "הוא", "דלא", "מצי", "מזבין", "לה"] ∧
     (words.drop 30).take 7 = ["אבל", "לשפחות", "אחר", "אישות", "מצי", "מזבין", "לה"]) ∧
    (allowed x = allowed y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 22).take 3 = ["לשפחות", "אחר", "שפחות"] ∧
     (words.drop 31).take 3 = ["לשפחות", "אחר", "אישות"]) ∧
    (¬ ∃ f : Status → Bool, ∀ s, f .service = allowed s) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have k := (h .marriage).symm.trans (h .service); contradiction

end Talmud.NahmanAndTheOrderOfTwoStatuses
