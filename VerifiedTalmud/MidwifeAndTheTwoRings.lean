import VerifiedTalmud.Catalog
/-! 72a:1. The objection imports the absence of impurity transfer between swallowed rings. The mishna reports impurity for the midwife. The objection precedes the discussion of the legal basis. -/
namespace Talmud.MidwifeAndTheTwoRings
open Catalog

def words : List String := ["והא", "עובר", "וחיה", "דכשתי", "טבעות", "דמו", "וקא", "מטמא", "לה", "עובר", "לחיה"]

abbrev inferred585 (likeRings : Bool) := !likeRings
abbrev reported585 := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["והא", "עובר", "וחיה", "דכשתי", "טבעות", "דמו"]) ∧
    (inferred585 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["וקא", "מטמא", "לה", "עובר", "לחיה"]) ∧
    (reported585 ≠ inferred585 true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MidwifeAndTheTwoRings
