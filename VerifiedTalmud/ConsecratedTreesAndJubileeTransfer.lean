import VerifiedTalmud.Catalog
/-! 14b:9. Compare separately consecrated trees with the qualifying seed field under the statutory formula. Assume the field meets the other requirements for transfer. -/
namespace Talmud.ConsecratedTreesAndJubileeTransfer
open Catalog

def words : List String := ["הקדיש", "אילנות", "פודה", "בשוויהן", "מאי", "טעמא", "{ויקרא", "כז", "}", "בית", "זרע", "אמר", "רחמנא", "ולא", "אילנות", "לא", "גאלן", "אין", "יוצאין", "לכהנים", "ביובל", "(ויקרא", "כז,", "כא)", "והיה", "השדה", "אמר", "רחמנא", "ולא", "אילנות"]

abbrev toPriests (field redeemed : Bool) := field && !redeemed
abbrev market (field : Bool) := !field

theorem textualCase (f : Bool) :
    ((words.drop 0).take 4 = ["הקדיש", "אילנות", "פודה", "בשוויהן"] ∧
     (words.drop 9).take 6 = ["בית", "זרע", "אמר", "רחמנא", "ולא", "אילנות"]) ∧
    (market f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (r : Bool) :
    ((words.drop 15).take 6 = ["לא", "גאלן", "אין", "יוצאין", "לכהנים", "ביובל"] ∧
     (words.drop 24).take 6 = ["והיה", "השדה", "אמר", "רחמנא", "ולא", "אילנות"]) ∧
    (toPriests true r ≠ toPriests false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ConsecratedTreesAndJubileeTransfer
