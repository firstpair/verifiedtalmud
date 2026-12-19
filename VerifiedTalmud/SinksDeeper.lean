import VerifiedTalmud.Catalog
/-! 26a:1. Yes. Deeper. -/
namespace Talmud.SinksDeeper
open Catalog

def words : List String := ["דשתיך", "טפי:"]

abbrev deeper4499 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["דשתיך"]) ∧
    (deeper4499 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["טפי:"]) ∧
    (deeper4499 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinksDeeper
