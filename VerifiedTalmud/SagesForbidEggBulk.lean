import VerifiedTalmud.Catalog
/-! 30b:1–2. Hold. Egg bulk. -/
namespace Talmud.SagesForbidEggBulk
open Catalog

def paragraph1 : List String := ["וחכמים", "אוסרין"]
def paragraph2 : List String := ["ותניא", "כביצה"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden4815 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["וחכמים"]) ∧
    (forbidden4815 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["ותניא", "כביצה"]) ∧
    (forbidden4815 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SagesForbidEggBulk
