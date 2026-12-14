import VerifiedTalmud.Catalog
/-! 12a:8–9. The paragraph does not say which of them holds which reading; only that they differ. Number the two by the order in which they came. Whichever came first prevails, so he fasts only if his vow came before the decree. -/
namespace Talmud.BoundOrForbiddenInTheScroll
open Catalog

def paragraph8 : List String := ["פליגי", "בהא", "רבי", "חייא", "ורבי", "שמעון", "ברבי", "חד", "אמר", "ייסר", "וחד", "אמר", "יאסר", "מ\"ד", "ייסר", "כדאמרינן", "למאן", "דאמר", "יאסר", "מאי", "היא"]
def paragraph9 : List String := ["דתניא", "במגילת", "תענית", "כל", "איניש", "דייתי", "עלוהי", "מקדמת", "דנא", "יאסר", "כיצד", "יחיד", "שקיבל", "עליו", "שני", "וחמישי", "(ושני)", "של", "כל", "השנה", "כולה", "ואירעו", "בם", "ימים", "טובים", "הכתובין", "במגילת", "תענית", "אם", "נדרו", "קודם", "לגזרתנו", "יבטיל", "נדרו", "את", "גזרתנו", "ואם", "גזרתנו", "קודמת", "לנדרו", "תבטל", "גזרתנו", "את", "נדרו"]

def words : List String := paragraph8 ++ paragraph9
def fits (a b : Bool) := a != b
abbrev fasts (vowDay decreeDay : Nat) := decide (vowDay < decreeDay)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 2).take 2 = ["רבי", "חייא"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 5).take 2 = ["שמעון", "ברבי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 7).take 6 = ["חד", "אמר", "ייסר", "וחד", "אמר", "יאסר"]) ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 49).take 16 = ["אם", "נדרו", "קודם", "לגזרתנו", "יבטיל", "נדרו", "את", "גזרתנו", "ואם", "גזרתנו", "קודמת", "לנדרו", "תבטל", "גזרתנו", "את", "נדרו"]) ∧
    (fasts 1 2 = true ∧ fasts 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoundOrForbiddenInTheScroll
