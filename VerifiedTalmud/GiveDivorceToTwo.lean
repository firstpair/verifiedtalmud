import VerifiedTalmud.Catalog
/-! 66a:17. Two. Give a get. -/
namespace Talmud.GiveDivorceToTwo
open Catalog

def words : List String := ["מתני׳", "אמר", "לשנים", "תנו", "גט", "לאשתי"]

abbrev agents4937 : Nat := 2

theorem textualCase  :
    ((words.drop 1).take 2 = ["אמר", "לשנים"]) ∧
    (agents4937 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["תנו", "גט", "לאשתי"]) ∧
    (agents4937 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiveDivorceToTwo
