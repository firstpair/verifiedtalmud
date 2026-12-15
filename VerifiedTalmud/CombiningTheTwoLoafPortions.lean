import VerifiedTalmud.Catalog
/-! 13b:19. Use half-olive units. Test only whether the quantity threshold is met, separately from the scope of invalidation. The conditional argument for Rabbi Yosei sums intended portions across the two loaves. Each unit is half an olive-bulk. -/
namespace Talmud.CombiningTheTwoLoafPortions
open Catalog

def words : List String := ["מני", "אילימא", "רבנן", "אפילו", "באחת", "מהן", "נמי", "אלא", "פשיטא", "רבי", "יוסי", "אי", "אמרת", "בשלמא", "חד", "גופא", "הוא", "מש\"ה", "מצטרף"]

abbrev reaches (combined : Bool) (x y : Nat) := if combined then 2 ≤ x+y else 2 ≤ x ∨ 2 ≤ y

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 9).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 7 = ["מני", "אילימא", "רבנן", "אפילו", "באחת", "מהן", "נמי"] ∧
     (words.drop 7).take 4 = ["אלא", "פשיטא", "רבי", "יוסי"]) ∧
    (reaches true 2 0 ∧ reaches false 2 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x y : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 8 = ["אי", "אמרת", "בשלמא", "חד", "גופא", "הוא", "מש\"ה", "מצטרף"]) ∧
    ((reaches true x y ∧ ¬ reaches false x y) ↔ x = 1 ∧ y = 1) := by
  refine ⟨by decide, ?_⟩
  unfold reaches; simp; omega

end Talmud.CombiningTheTwoLoafPortions
