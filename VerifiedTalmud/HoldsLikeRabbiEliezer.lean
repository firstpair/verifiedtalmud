import VerifiedTalmud.Catalog
/-! 74b:2. Say. Like Rabbi Eliezer. -/
namespace Talmud.HoldsLikeRabbiEliezer
open Catalog

def words : List String := ["ואיבעית", "אימא", "סבר", "לה", "כר'", "אליעזר"]

abbrev follows4757 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 2 = ["כר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 2 = ["ואיבעית", "אימא"]) ∧
    (follows4757 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 4 = ["סבר", "לה", "כר'", "אליעזר"]) ∧
    (follows4757 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HoldsLikeRabbiEliezer
