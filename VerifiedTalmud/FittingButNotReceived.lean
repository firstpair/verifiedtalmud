import VerifiedTalmud.Catalog
/-! 36a:1. The flag says whether he seized it. When he seized. -/
namespace Talmud.FittingButNotReceived
open Catalog

def words : List String := ["ראוי", "ליטול", "ואין", "לו", "והתניא", "הרי", "זה", "משתלם", "לקטן", "מן", "המועד", "ולגדול", "מן", "התם", "דתפס:"]

abbrev receives2986 (seized : Bool) : Bool := seized

theorem textualCase  :
    ((words.drop 0).take 4 = ["ראוי", "ליטול", "ואין", "לו"]) ∧
    (receives2986 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["ולגדול", "מן", "התם", "דתפס:"]) ∧
    (receives2986 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FittingButNotReceived
