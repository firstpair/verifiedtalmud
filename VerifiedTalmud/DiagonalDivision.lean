import VerifiedTalmud.Catalog
/-! 13a:1. The flag says whether there is water on both sides. Diagonally. -/
namespace Talmud.DiagonalDivision
open Catalog

def words : List String := ["חד", "גיסא", "נגרא", "וחד", "גיסא", "נהרא", "פלגין", "לה", "בקרנא", "זול:"]

abbrev diagonal3465 (channelAndRiver : Bool) : Bool := channelAndRiver

theorem textualCase  :
    ((words.drop 0).take 6 = ["חד", "גיסא", "נגרא", "וחד", "גיסא", "נהרא"]) ∧
    (diagonal3465 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["פלגין", "לה", "בקרנא", "זול:"]) ∧
    (diagonal3465 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DiagonalDivision
