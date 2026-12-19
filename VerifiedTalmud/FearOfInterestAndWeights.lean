import VerifiedTalmud.Catalog
/-! 33b:4. Rabbi Elazar derives otherwise. From face, face. -/
namespace Talmud.FearOfInterestAndWeights
open Catalog

def words : List String := ["ואימא", "מוראת", "רבית", "ומוראת", "משקלות", "ר'", "אלעזר", "פני", "פני", "גמר"]

abbrev derivation3646 : String := "face, face"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 2 = ["ר'", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 5 = ["ואימא", "מוראת", "רבית", "ומוראת", "משקלות"]) ∧
    (derivation3646 = "face, face") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 7).take 3 = ["פני", "פני", "גמר"]) ∧
    (derivation3646 = "face, face") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FearOfInterestAndWeights
