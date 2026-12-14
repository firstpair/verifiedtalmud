import VerifiedTalmud.Catalog
/-! 31b:9. Let d be one day’s journey in a common unit and measure both limits from Jerusalem along one line. Assume each place lies within one day’s journey of Jerusalem on the same line. The named towns mark the limits and their actual distances are not assumed. -/
namespace Talmud.FourthYearVineyardRadius
open Catalog

def words : List String := ["רב", "פפא", "אמר", "כרם", "רבעי", "(דתניא)", "כרם", "רבעי", "היה", "עולה", "לירושלים", "מהלך", "יום", "לכל", "צד", "וזו", "היא", "תחומה", "אילת", "מן", "(הצפון)", "ועקרבת", "מן", "(הדרום)", "לוד", "מן", "המערב", "וירדן", "מן", "המזרח"]

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 1 = ["פפא"]) else
  false

theorem textualCase (n s d : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 11).take 4 = ["מהלך", "יום", "לכל", "צד"]) ∧
    (n = d → s = d → n + s = 2*d) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w e d : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 24).take 6 = ["לוד", "מן", "המערב", "וירדן", "מן", "המזרח"]) ∧
    (w ≤ d → e ≤ d → w + e ≤ 2*d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourthYearVineyardRadius
