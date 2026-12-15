import VerifiedTalmud.Catalog
/-! 53b:9–10. Express the supplement as a quarter of principal by cross multiplication, in common units. The challenge to the principal reading remains unresolved in this paragraph. -/
namespace Talmud.TheSmallTitheAndItsSupplement
open Catalog

def paragraph9 : List String := ["מיתיבי", "מעשר", "שני", "שאין", "בו", "שוה", "פרוטה", "דיו", "שיאמר", "הוא", "וחומשו", "מחולל", "על", "מעות", "הראשונות"]
def paragraph10 : List String := ["בשלמא", "למאן", "דאמר", "אין", "בחומשו", "היינו", "דקתני", "דיו", "דאע\"ג", "דבדידיה", "אית", "ביה", "כיון", "דבחומשיה", "ליכא", "שפיר", "אלא", "למ\"ד", "אין", "בו", "מאי", "דיו", "קשיא"]

def words : List String := paragraph9 ++ paragraph10
abbrev smallTithe (n p : Nat) := n < p
abbrev smallSupplement (n p : Nat) := n < 4*p

theorem textualCase (n p : Nat) :
    ((words.drop 1).take 6 = ["מעשר", "שני", "שאין", "בו", "שוה", "פרוטה"] ∧
     (words.drop 9).take 6 = ["הוא", "וחומשו", "מחולל", "על", "מעות", "הראשונות"]) ∧
    (smallTithe n p → smallSupplement n p) := by
  refine ⟨by decide, ?_⟩
  unfold smallTithe smallSupplement
  omega

theorem consequence (n p : Nat) :
    ((words.drop 23).take 8 = ["דאע\"ג", "דבדידיה", "אית", "ביה", "כיון", "דבחומשיה", "ליכא", "שפיר"] ∧
     (words.drop 31).take 7 = ["אלא", "למ\"ד", "אין", "בו", "מאי", "דיו", "קשיא"]) ∧
    ((smallSupplement n p ∧ ¬ smallTithe n p) ↔ p ≤ n ∧ n < 4*p) := by
  refine ⟨by decide, ?_⟩
  unfold smallSupplement smallTithe
  omega

end Talmud.TheSmallTitheAndItsSupplement
