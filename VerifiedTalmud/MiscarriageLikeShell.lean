import VerifiedTalmud.Catalog
/-! 22a:14. Miscarriage. In water. -/
namespace Talmud.MiscarriageLikeShell
open Catalog

def words : List String := ["הא", "נמי", "תניתוה", "המפלת", "כמין", "קליפה", "כמין", "שערה", "כמין", "עפר", "כמין", "יבחושין", "אדומין", "תטיל", "למים"]

abbrev water5429 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 5 = ["המפלת", "כמין", "קליפה", "כמין", "שערה"]) ∧
    (water5429 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 2 = ["תטיל", "למים"]) ∧
    (water5429 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MiscarriageLikeShell
