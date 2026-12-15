import VerifiedTalmud.Catalog
/-! 42a:1–2. Model the Mishnah cited against Rav. Treat unsold and sold assets as disjoint amounts with other priorities fixed. If the unsold fund covers the debt, both routes give the full amount. This limits the comparison without resolving the challenge. -/
namespace Talmud.RavAndThePurchasersInquiry
open Catalog

def paragraph1 : List String := ["אינהו", "אפסידו", "אנפשייהו"]
def paragraph2 : List String := ["ומי", "אמר", "רב", "הכי", "והתנן", "המלוה", "את", "חבירו", "בשטר", "גובה", "מנכסים", "משועבדים", "ע\"י", "עדים", "גובה", "מנכסים", "בני", "חורין"]

def words : List String := paragraph1 ++ paragraph2
abbrev collectible (written : Bool) (debt free sold : Nat) := min debt (free + if written then sold else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 1 = ["רב"]) else
  false

theorem textualCase (d f s : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 11).take 4 = ["בשטר", "גובה", "מנכסים", "משועבדים"] ∧
     (words.drop 15).take 6 = ["ע\"י", "עדים", "גובה", "מנכסים", "בני", "חורין"]) ∧
    (collectible true d f s > collectible false d f s ↔ f < d ∧ 0 < s) := by
  refine ⟨by decide, ?_⟩
  simp [collectible] <;> omega

theorem consequence (d f s : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 3 = ["אינהו", "אפסידו", "אנפשייהו"] ∧
     (words.drop 3).take 4 = ["ומי", "אמר", "רב", "הכי"]) ∧
    (d ≤ f → collectible true d f s = d ∧ collectible false d f s = d) := by
  refine ⟨by decide, ?_⟩
  simp [collectible] <;> omega

end Talmud.RavAndThePurchasersInquiry
