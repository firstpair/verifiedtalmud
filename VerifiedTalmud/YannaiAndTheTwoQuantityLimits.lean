import VerifiedTalmud.Catalog
/-! 81a:7. Rabbi Yannai gives different measures for a fixed place and a place that is not fixed. Encode the amounts in common units, without assuming which is greater. The tests disagree exactly above the smaller allowance and at or below the larger. Leaving aside the separate exception reported by Rav Sheshet, agreement about every possible quantity forces equality of the two allowed amounts. -/
namespace Talmud.YannaiAndTheTwoQuantityLimits
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אבל", "לא", "את", "הפאייס", "מאי", "פאייס", "אמר", "רבי", "זירא", "כרשיני", "בבלייתא", "אמר", "רבא", "אסור", "למשמש", "בצרור", "בשבת", "כדרך", "שממשמש", "בחול", "מתקיף", "לה", "מר", "זוטרא", "ליסתכן", "כלאחר", "יד", "אמר", "רבי", "ינאי", "אם", "יש", "מקום", "קבוע", "לבית", "הכסא", "מלא", "היד", "אם", "לאו", "כהכרע", "מדוכה", "קטנה", "של", "בשמים", "אמר", "רב", "ששת", "אם", "יש", "עליה", "עד", "מותר"]

def limit (fixed : Bool) (hand small : Nat) := if fixed then hand else small

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 31).take 2 = ["רבי", "ינאי"]) else
  if p = «rav-sheshet» then decide ((words.drop 49).take 2 = ["רב", "ששת"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav-zera» then decide ((words.drop 10).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (n a b : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 33).take 8 = ["אם", "יש", "מקום", "קבוע", "לבית", "הכסא", "מלא", "היד"] ∧
     (words.drop 41).take 7 = ["אם", "לאו", "כהכרע", "מדוכה", "קטנה", "של", "בשמים"]) ∧
    (((n ≤ limit true a b) ↔ ¬ n ≤ limit false a b) ↔ min a b < n ∧ n ≤ max a b) := by
  refine ⟨by decide, ?_⟩
  simp [limit]; omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 33).take 4 = ["אם", "יש", "מקום", "קבוע"] ∧
     (words.drop 41).take 7 = ["אם", "לאו", "כהכרע", "מדוכה", "קטנה", "של", "בשמים"] ∧
     (words.drop 51).take 5 = ["אם", "יש", "עליה", "עד", "מותר"]) ∧
    ((∀ n, n ≤ limit true a b ↔ n ≤ limit false a b) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  simp only [limit, ite_true, Bool.false_eq_true, ite_false]
  constructor
  · intro h; have u := h a; have v := h b; omega
  · rintro rfl; simp

end Talmud.YannaiAndTheTwoQuantityLimits
