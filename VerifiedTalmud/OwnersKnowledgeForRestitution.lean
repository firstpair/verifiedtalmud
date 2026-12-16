import VerifiedTalmud.Catalog
/-! 41a:1. This completes Rabbi Akiva’s statement on 40b. Without owner awareness even replacement fails. Holding all other conditions fixed, recognition of the return depends on owner knowledge. -/
namespace Talmud.OwnersKnowledgeForRestitution
open Catalog

def words : List String := ["צריך", "דעת", "בעלים"]

abbrev restored509 (replaced aware : Bool) := replaced && aware

theorem textualCase (r : Bool) :
    ((words.drop 0).take 3 = ["צריך", "דעת", "בעלים"]) ∧
    (restored509 r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    ((words.drop 0).take 3 = ["צריך", "דעת", "בעלים"]) ∧
    (restored509 true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.OwnersKnowledgeForRestitution
