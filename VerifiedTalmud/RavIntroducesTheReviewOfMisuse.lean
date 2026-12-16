import VerifiedTalmud.Catalog
/-! 53b:9. The speaker tag introduces the review on 54a. The two flags indicate whether misuse desacralizes the property in the unwitting and intentional cases respectively. The next page reports that Rav did not find this pattern in Rabbi Meir’s statements. The test isolates the sought distinction without assigning a ruling to the introductory words. -/
namespace Talmud.RavIntroducesTheReviewOfMisuse
open Catalog

def words : List String := ["אמר", "רב"]

abbrev pattern674 (unwitting deliberate : Bool) := !unwitting && deliberate

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase (u d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 2 = ["אמר", "רב"]) ∧
    (pattern674 u d = true ↔ u = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases d <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 2 = ["אמר", "רב"]) ∧
    (pattern674 x x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.RavIntroducesTheReviewOfMisuse
