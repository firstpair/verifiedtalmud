import VerifiedTalmud.Catalog
/-! 83b:1. True denotes profanation. Once already in that state there can be no new transition into it in this model. With the same final state, the initial condition distinguishes a new change from persistence of the old one. -/
namespace Talmud.AlreadyProfanedTerumaAndNewProfanation
open Catalog

def words : List String := ["פרט", "לזו", "שמחוללת", "ועומדת:"]

abbrev fresh116 (beforeState afterState : Bool) := !beforeState && afterState

theorem textualCase (a : Bool) :
    ((words.drop 0).take 4 = ["פרט", "לזו", "שמחוללת", "ועומדת:"]) ∧
    (fresh116 true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b : Bool) :
    ((words.drop 2).take 2 = ["שמחוללת", "ועומדת:"]) ∧
    (fresh116 b true = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AlreadyProfanedTerumaAndNewProfanation
