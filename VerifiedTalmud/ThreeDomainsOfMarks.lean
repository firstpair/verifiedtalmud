import VerifiedTalmud.Catalog
/-! 87b:13. The repeated construct introduces a person, houses and garments, in that order. Each of the three occurrences introduces a distinct object. The distinction concerns the domain, leaving each domain’s detailed rules open. -/
namespace Talmud.ThreeDomainsOfMarks
open Catalog

def words : List String := ["בין", "נגע", "לנגע", "בין", "נגעי", "אדם", "נגעי", "בתים", "נגעי", "בגדים"]

abbrev pairs231 := words.drop 4
abbrev objects231 := [pairs231[1]?, pairs231[3]?, pairs231[5]?]

theorem textualCase  :
    ((words.drop 3).take 7 = ["בין", "נגעי", "אדם", "נגעי", "בתים", "נגעי", "בגדים"]) ∧
    (objects231 = [some "אדם", some "בתים", some "בגדים"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 3 = ["בין", "נגע", "לנגע"] ∧
     (words.drop 4).take 6 = ["נגעי", "אדם", "נגעי", "בתים", "נגעי", "בגדים"]) ∧
    ((pairs231.filter (fun w => w == "נגעי")).length = 3 ∧ objects231.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeDomainsOfMarks
