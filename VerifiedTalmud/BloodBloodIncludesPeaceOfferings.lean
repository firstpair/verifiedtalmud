import VerifiedTalmud.Catalog
/-! 81b:1. The number counts the kinds included: its own substitute only. Thanks and peace offerings. -/
namespace Talmud.BloodBloodIncludesPeaceOfferings
open Catalog

def words : List String := ["ת\"ל", "דם", "דם", "שיכול", "אין", "לי", "אלא", "אלו", "שנתערבו", "בתמורתה", "שאף", "מחיים", "תקרב", "מנין", "לרבות", "תודה", "ושלמים"]

abbrev included2367 (twice : Bool) : Nat := if twice then 2 else 1

theorem textualCase  :
    ((words.drop 4).take 9 = ["אין", "לי", "אלא", "אלו", "שנתערבו", "בתמורתה", "שאף", "מחיים", "תקרב"]) ∧
    (included2367 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["מנין", "לרבות", "תודה", "ושלמים"]) ∧
    (included2367 true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodBloodIncludesPeaceOfferings
