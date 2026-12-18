import VerifiedTalmud.Catalog
/-! 33b:1. The flag says whether he admitted. He admitted entirely. -/
namespace Talmud.OnceHeAdmitted
open Catalog

def words : List String := ["כיון", "דאודי", "אודי:"]

abbrev liable3395 (admitted : Bool) : Bool := admitted

theorem textualCase  :
    ((words.drop 0).take 2 = ["כיון", "דאודי"]) ∧
    (liable3395 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["אודי:"]) ∧
    (liable3395 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnceHeAdmitted
