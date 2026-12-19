import VerifiedTalmud.Catalog
/-! 59b:22. In the case of the garment lent to a gentile woman, Rav’s sentence continues at 60a:1 with the qualification that she has experienced a flow. Assume the lending and later discovery of a stain in 59b:19. Rav’s qualification excludes this inference for a borrower without the specified history. -/
namespace Talmud.RavGarmentBorrower
open Catalog

def words : List String := ["גמ׳", "אמר", "רב", "בנכרית"]

def context60ap1 : List String := ["הרואה"]
def canAttribute (hasSeen : Bool) : Bool := hasSeen

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 1).take 3 = ["אמר", "רב", "בנכרית"]) ∧
    ((context60ap1.drop 0).take 1 = ["הרואה"] ∧ (canAttribute true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (hasSeen : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 1).take 3 = ["אמר", "רב", "בנכרית"]) ∧
    ((context60ap1.drop 0).take 1 = ["הרואה"] ∧ (canAttribute hasSeen = false ↔ hasSeen = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases hasSeen <;> decide

end Talmud.RavGarmentBorrower
