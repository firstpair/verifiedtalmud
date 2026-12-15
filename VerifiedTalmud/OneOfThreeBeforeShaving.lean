import VerifiedTalmud.Catalog
/-! 28b:4–5. Record completed offerings at the time of shaving. Use only the stated sufficiency test. The three flags stand for the burnt, peace and sin offerings. Test whether any has been completed. -/
namespace Talmud.OneOfThreeBeforeShaving
open Catalog

def paragraph4 : List String := ["אמרי", "אי", "דשחט", "עולה", "או", "שלמים", "ה\"נ", "אלא", "הכא", "במאי", "עסקינן", "כגון", "ששחט", "חטאת", "ברישא"]
def paragraph5 : List String := ["כדתנן", "אם", "גילח", "על", "אחת", "משלשתן", "יצא:"]

def words : List String := paragraph4 ++ paragraph5
abbrev afterOne (burnt peace sinOffering : Bool) := burnt || peace || sinOffering

theorem textualCase  :
    ((words.drop 11).take 4 = ["כגון", "ששחט", "חטאת", "ברישא"] ∧
     (words.drop 16).take 6 = ["אם", "גילח", "על", "אחת", "משלשתן", "יצא:"]) ∧
    (afterOne false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b p s : Bool) :
    ((words.drop 16).take 6 = ["אם", "גילח", "על", "אחת", "משלשתן", "יצא:"]) ∧
    (afterOne b p s = afterOne p s b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> cases s <;> decide

end Talmud.OneOfThreeBeforeShaving
