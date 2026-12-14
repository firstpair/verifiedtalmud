import VerifiedTalmud.Catalog
/-! 82b:13. Count meals. Each participant requires food for two meals. Let w and s be a person’s weekday and Sabbath meal sizes. Each sage names the one he takes to be smaller, and one of the two is no larger than the other. -/
namespace Talmud.TwoMealsMeasure
open Catalog

def words : List String := ["מתני׳", "כמה", "הוא", "שיעורו", "מזון", "שתי", "סעודות", "לכל", "אחד", "ואחד", "מזונו", "לחול", "ולא", "לשבת", "דברי", "רבי", "מאיר", "רבי", "יהודה", "אומר", "לשבת", "ולא", "לחול", "וזה", "וזה", "מתכוונים", "להקל"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 1 = ["יהודה"]) else
  false

theorem textualCase (m p : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 6 = ["מזון", "שתי", "סעודות", "לכל", "אחד", "ואחד"]) ∧
    (m = 2*p → 2*(p+1) = m + 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w s : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 4 = ["וזה", "וזה", "מתכוונים", "להקל"]) ∧
    (w ≤ s ∨ s ≤ w) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoMealsMeasure
