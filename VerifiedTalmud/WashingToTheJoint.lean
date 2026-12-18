import VerifiedTalmud.Catalog
/-! 106a:17. Extent 1 is the finger joint; teruma requires more. Farther. -/
namespace Talmud.WashingToTheJoint
open Catalog

def words : List String := ["תנו", "רבנן", "נטילת", "ידים", "לחולין", "עד", "הפרק", "לתרומה"]

abbrev extent2507 (teruma : Bool) : Nat := if teruma then 2 else 1

theorem textualCase  :
    ((words.drop 2).take 5 = ["נטילת", "ידים", "לחולין", "עד", "הפרק"]) ∧
    (extent2507 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 1 = ["לתרומה"]) ∧
    (extent2507 true > extent2507 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WashingToTheJoint
