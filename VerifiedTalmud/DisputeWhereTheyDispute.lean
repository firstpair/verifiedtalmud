import VerifiedTalmud.Catalog
/-! 30b:2. Asked. Only where they disagree. -/
namespace Talmud.DisputeWhereTheyDispute
open Catalog

def words : List String := ["ולא", "פליגי", "והא", "מיפלג", "פליגי", "א\"ל", "פליגי", "במאי", "דפליגי", "ולא", "פליגי", "במאי", "דלא", "פליגי"]

abbrev disputeAll3797 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["ולא", "פליגי", "והא", "מיפלג", "פליגי"]) ∧
    (disputeAll3797 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 8 = ["פליגי", "במאי", "דפליגי", "ולא", "פליגי", "במאי", "דלא", "פליגי"]) ∧
    (disputeAll3797 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisputeWhereTheyDispute
