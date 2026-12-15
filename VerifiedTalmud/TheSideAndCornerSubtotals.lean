import VerifiedTalmud.Catalog
/-! 57a:1. Use the aligned unit of one million square cubits for each unit of the two subtotals. Measure both in millions of square cubits and impose only equality and the reported total. -/
namespace Talmud.TheSideAndCornerSubtotals
open Catalog

def words : List String := ["דל", "ארבע", "דתחומין", "וארבע", "דקרנות", "כמה", "הוי", "תמניא"]

abbrev combined (sides corners : Nat) := sides + corners
abbrev squareCubits (millions : Nat) := millions * 1000000

theorem textualCase  :
    ((words.drop 0).take 8 = ["דל", "ארבע", "דתחומין", "וארבע", "דקרנות", "כמה", "הוי", "תמניא"]) ∧
    (squareCubits (combined 4 4) = 8000000) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s c : Nat) :
    ((words.drop 1).take 7 = ["ארבע", "דתחומין", "וארבע", "דקרנות", "כמה", "הוי", "תמניא"]) ∧
    (s = c → combined s c = 8 → s = 4 ∧ c = 4) := by
  refine ⟨by decide, ?_⟩
  unfold combined; omega

end Talmud.TheSideAndCornerSubtotals
