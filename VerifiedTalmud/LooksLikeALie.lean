import VerifiedTalmud.Catalog
/-! 20b:1. The flag says whether it looks like a lie. Does not. -/
namespace Talmud.LooksLikeALie
open Catalog

def words : List String := ["האי", "מיחזי", "כשקרא", "האי", "לא", "מיחזי", "כשקרא"]

abbrev allowed3446 (looksFalse : Bool) : Bool := !looksFalse

theorem textualCase  :
    ((words.drop 0).take 3 = ["האי", "מיחזי", "כשקרא"]) ∧
    (allowed3446 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["האי", "לא", "מיחזי", "כשקרא"]) ∧
    (allowed3446 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LooksLikeALie
