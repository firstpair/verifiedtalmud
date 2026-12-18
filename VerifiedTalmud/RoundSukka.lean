import VerifiedTalmud.Catalog
/-! 7b:18. The flag says whether it has corners. It has no corners. -/
namespace Talmud.RoundSukka
open Catalog

def words : List String := ["אחרים", "דתניא", "אחרים", "אומרים", "סוכה", "העשויה", "כשובך", "פסולה", "לפי", "שאין", "לה", "זויות"]

abbrev fit2786 (corners : Bool) : Bool := corners

theorem textualCase  :
    ((words.drop 2).take 6 = ["אחרים", "אומרים", "סוכה", "העשויה", "כשובך", "פסולה"]) ∧
    (fit2786 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["לפי", "שאין", "לה", "זויות"]) ∧
    (fit2786 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoundSukka
