import VerifiedTalmud.Catalog
/-! 66b:4. There is still one writer. Count only signatures in the designated group of ten. Assume each available member can sign and all other requirements are met. Nine remaining after one death fall within this interval. -/
namespace Talmud.AllTenMustSign
open Catalog

def words : List String := ["אמר", "לעשרה", "כתבו", "ותנו", "גט", "לאשתי", "אחד", "כותב", "ושנים", "חותמין", "כולכם", "כתובו", "אחד", "כותב", "וכולם", "חותמין", "לפיכך", "אם", "מת", "אחד", "מהן", "הרי", "זה", "גט", "בטל:"]

abbrev required (allTen : Bool) : Nat := if allTen then 10 else 2
abbrev enough (allTen : Bool) (available : Nat) := required allTen ≤ available

theorem textualCase  :
    ((words.drop 0).take 10 = ["אמר", "לעשרה", "כתבו", "ותנו", "גט", "לאשתי", "אחד", "כותב", "ושנים", "חותמין"] ∧
     (words.drop 10).take 6 = ["כולכם", "כתובו", "אחד", "כותב", "וכולם", "חותמין"]) ∧
    (required true - required false = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 16).take 9 = ["לפיכך", "אם", "מת", "אחד", "מהן", "הרי", "זה", "גט", "בטל:"]) ∧
    ((enough false n ∧ ¬ enough true n) ↔ 2 ≤ n ∧ n < 10) := by
  refine ⟨by decide, ?_⟩
  unfold enough required; simp

end Talmud.AllTenMustSign
