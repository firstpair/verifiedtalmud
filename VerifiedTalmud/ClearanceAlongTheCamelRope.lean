import VerifiedTalmud.Catalog
/-! 54b:1. Use a positive number of subdivisions per handbreadth. The minimum is inclusive and one subdivision less fails. The intervening segment has a minimum height. For the free end use the stricter practical limit from 54a. Both can hold while the same numerical length at the boundary receives opposite results. -/
namespace Talmud.ClearanceAlongTheCamelRope
open Catalog

def words : List String := ["והתניא", "ובלבד", "שיגביה", "מן", "הקרקע", "טפח", "כי", "תניא", "ההיא", "בחבלא", "דביני", "ביני:"]

abbrev clear142 (height unit : Nat) := unit ≤ height
abbrev practice142 (tail unit : Nat) := tail < unit

theorem textualCase (u : Nat) :
    ((words.drop 1).take 5 = ["ובלבד", "שיגביה", "מן", "הקרקע", "טפח"]) ∧
    (0 < u → clear142 u u ∧ ¬ clear142 (u-1) u) := by
  refine ⟨by decide, ?_⟩
  unfold clear142; omega

theorem consequence (u : Nat) :
    ((words.drop 6).take 6 = ["כי", "תניא", "ההיא", "בחבלא", "דביני", "ביני:"]) ∧
    (0 < u → clear142 u u ∧ practice142 0 u ∧ ¬ practice142 u u) := by
  refine ⟨by decide, ?_⟩
  unfold clear142 practice142; omega

end Talmud.ClearanceAlongTheCamelRope
