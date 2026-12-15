import VerifiedTalmud.Catalog
/-! 12b:9–10. Fenugreek from when it sprouts; grain and olives from when they reach a third. The model gives growth in thirds; sprouting for seed counts as stage 1. From when it sprouts for seed, i.e. when its seeds could grow again; mere sprouting from the ground is stage 0. -/
namespace Talmud.FenugreekFromWhenItSproutsForSeed
open Catalog

def paragraph9 : List String := ["תנן", "התם", "התלתן", "משתצמח", "התבואה", "והזיתים", "משיביאו", "שליש"]
def paragraph10 : List String := ["מאי", "משתצמח", "משתצמח", "לזרעים"]

def words : List String := paragraph9 ++ paragraph10
abbrev obligated (crop : String) (stage : Nat) : Bool := if crop = "fenugreek" then decide (stage ≥ 1) else decide (stage ≥ 3)

theorem textualCase  :
    ((words.drop 2).take 6 = ["התלתן", "משתצמח", "התבואה", "והזיתים", "משיביאו", "שליש"]) ∧
    (obligated "fenugreek" 1 = true ∧ obligated "grain" 2 = false ∧ obligated "olives" 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["מאי", "משתצמח", "משתצמח", "לזרעים"]) ∧
    (obligated "fenugreek" 0 = false ∧ obligated "fenugreek" 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FenugreekFromWhenItSproutsForSeed
