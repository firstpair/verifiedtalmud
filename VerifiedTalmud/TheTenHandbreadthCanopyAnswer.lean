import VerifiedTalmud.Catalog
/-! 10b:9. Fix the sheet over a four-post bed. Model the answer by a ten-handbreadth threshold for the cited objection. Compare consecutive integral heights for the same canopy. This only tests the height distinction advanced here. -/
namespace Talmud.TheTenHandbreadthCanopyAnswer
open Catalog

def words : List String := ["ת\"ש", "או", "שפירס", "על", "גבי", "קינופות", "פסולה", "התם", "נמי", "דגביהי", "עשרה"]

abbrev objection288 (sheet : Bool) (height : Nat) := sheet = true ∧ 10 ≤ height

theorem textualCase (n : Nat) :
    ((words.drop 1).take 6 = ["או", "שפירס", "על", "גבי", "קינופות", "פסולה"] ∧
     (words.drop 7).take 4 = ["התם", "נמי", "דגביהי", "עשרה"]) ∧
    (objection288 true 10 ∧ (n < 10 → ¬ objection288 true n)) := by
  refine ⟨by decide, ?_⟩
  simp [objection288]

theorem consequence (n : Nat) :
    ((words.drop 7).take 4 = ["התם", "נמי", "דגביהי", "עשרה"]) ∧
    ((¬ objection288 true n ∧ objection288 true (n+1)) ↔ n = 9) := by
  refine ⟨by decide, ?_⟩
  simp [objection288]; omega

end Talmud.TheTenHandbreadthCanopyAnswer
