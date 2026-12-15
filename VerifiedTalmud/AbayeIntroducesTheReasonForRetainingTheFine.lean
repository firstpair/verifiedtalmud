import VerifiedTalmud.Catalog
/-! 38b:16. Read the first two words as a reporting formula and the third as introducing the reason. The sentence continues on 39a. Test the boundary of the quoted text only. -/
namespace Talmud.AbayeIntroducesTheReasonForRetainingTheFine
open Catalog

def words : List String := ["אמר", "אביי", "כדי"]

abbrev speaker := «abaye»
abbrev purpose := words.drop 2

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["אמר", "אביי", "כדי"]) ∧
    (speaker = «abaye» ∧ words.take 2 = ["אמר","אביי"] ∧ purpose.head? = some "כדי") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 2 = ["אביי", "כדי"]) ∧
    (purpose.length = 1 ∧ purpose.drop 1 = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeIntroducesTheReasonForRetainingTheFine
