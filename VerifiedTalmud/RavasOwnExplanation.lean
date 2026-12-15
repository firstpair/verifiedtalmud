import VerifiedTalmud.Catalog
/-! 24a:26. The subject Rava is followed by the phrase marking the reason as his own. The answer proposes this as a possibility. The verb closes the clause. The four words contain no following chain of transmission. -/
namespace Talmud.RavasOwnExplanation
open Catalog

def words : List String := ["רבא", "טעמא", "דנפשיה", "קאמר"]

abbrev attribution := words.take 1
abbrev rationale := (words.drop 1).take 2

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["רבא", "טעמא", "דנפשיה"]) ∧
    (attribution = ["רבא"] ∧ rationale = ["טעמא","דנפשיה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 1).take 3 = ["טעמא", "דנפשיה", "קאמר"]) ∧
    (words = attribution ++ rationale ++ ["קאמר"] ∧ (words.drop 4).isEmpty = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavasOwnExplanation
