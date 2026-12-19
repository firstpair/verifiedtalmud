import VerifiedTalmud.Catalog
/-! 25b:7. No. Suspended guilt for carcass. -/
namespace Talmud.NotLikeRabbiEliezer
open Catalog

def words : List String := ["ודלא", "כר'", "אליעזר", "דאמר", "אשם", "תלוי", "בא", "על", "הנבלה"]

abbrev follows4667 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["כר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 3 = ["ודלא", "כר'", "אליעזר"]) ∧
    (follows4667 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 5 = ["אשם", "תלוי", "בא", "על", "הנבלה"]) ∧
    (follows4667 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotLikeRabbiEliezer
