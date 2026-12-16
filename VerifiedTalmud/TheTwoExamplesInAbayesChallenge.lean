import VerifiedTalmud.Catalog
/-! 50b:13. The objection continues on 51a. Under the answer there the first example satisfies the scattering criterion when the material is moist. The liquid case is conceded. The next page resolves the apparent difference by restricting the first case to material that breaks apart. -/
namespace Talmud.TheTwoExamplesInAbayesChallenge
open Catalog

def words : List String := ["איתיביה", "ספת", "לה", "צואה", "או", "שנסך", "לפניה", "עביט", "של", "מימי", "רגלים"]

abbrev scatters471 (liquid moist : Bool) := liquid || moist

theorem textualCase (m : Bool) :
    ((words.drop 0).take 4 = ["איתיביה", "ספת", "לה", "צואה"]) ∧
    (scatters471 false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 4).take 7 = ["או", "שנסך", "לפניה", "עביט", "של", "מימי", "רגלים"]) ∧
    (scatters471 true false ≠ scatters471 false m ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheTwoExamplesInAbayesChallenge
