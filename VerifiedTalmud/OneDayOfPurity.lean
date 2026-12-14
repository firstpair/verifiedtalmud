import VerifiedTalmud.Catalog
/-! 19a:10. The plural “first days” is read as at least two days. Ulla restricts Rabbi Eliezer’s rule to one who vowed while impure. -/
namespace Talmud.OneDayOfPurity
open Catalog

def words : List String := ["ר\"א", "אומר", "לא", "בו", "ביום", "שנאמר", "(במדבר", "ו,", "יב)", "והימים", "הראשונים", "יפלו", "עד", "שיהיו", "ימים", "ראשונים:", "אמר", "עולא", "לא", "אמר", "רבי", "אליעזר", "אלא", "בטמא", "שנזר", "אבל", "בנזיר", "טהור", "שנטמא", "אפילו", "יום", "אחד", "סותר"]

abbrev cancels (vowedWhileImpure : Bool) (pureDays : Nat) : Bool := if vowedWhileImpure then decide (2 ≤ pureDays) else decide (1 ≤ pureDays)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 16).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 20).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 6 = ["והימים", "הראשונים", "יפלו", "עד", "שיהיו", "ימים"]) ∧
    (cancels true 1 = false ∧ cancels true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 8 = ["אבל", "בנזיר", "טהור", "שנטמא", "אפילו", "יום", "אחד", "סותר"]) ∧
    (cancels false 1 = true ∧ cancels false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneDayOfPurity
