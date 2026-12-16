import VerifiedTalmud.Catalog
/-! 48a:1. The verse is expounded using the permitted wine remaining in the vat. The total includes the prohibited quantity in addition to two hundred times that quantity. In equal units the boundary itself passes, while one permitted unit less fails. -/
namespace Talmud.TwoHundredPermittedPortions
open Catalog

def words : List String := ["(יחזקאל", "מה,", "טו)", "מן", "המאתים", "ממותר", "שתי", "מאות", "שנשתיירו", "בבור", "מכאן", "לערלה", "שבטילה", "במאתים"]

abbrev diluted779 (permitted orla : Nat) := 200 * orla ≤ permitted

theorem textualCase (p q : Nat) :
    ((words.drop 3).take 7 = ["מן", "המאתים", "ממותר", "שתי", "מאות", "שנשתיירו", "בבור"]) ∧
    (diluted779 p q ↔ 201 * q ≤ p + q) := by
  refine ⟨by decide, ?_⟩
  unfold diluted779
  omega

theorem consequence (q : Nat) :
    ((words.drop 10).take 4 = ["מכאן", "לערלה", "שבטילה", "במאתים"]) ∧
    (0 < q → diluted779 (200 * q) q ∧ ¬ diluted779 (200 * q - 1) q) := by
  refine ⟨by decide, ?_⟩
  unfold diluted779
  omega

end Talmud.TwoHundredPermittedPortions
