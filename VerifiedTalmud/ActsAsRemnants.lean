import VerifiedTalmud.Catalog
/-! 17b:1. The flag says whether he humbles himself. Makes himself a remnant. -/
namespace Talmud.ActsAsRemnants
open Catalog

def words : List String := ["למי", "שמשים", "עצמו", "כשירים"]

abbrev forgiven3720 (humble : Bool) : Bool := humble

theorem textualCase  :
    ((words.drop 0).take 1 = ["למי"]) ∧
    (forgiven3720 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["שמשים", "עצמו", "כשירים"]) ∧
    (forgiven3720 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ActsAsRemnants
