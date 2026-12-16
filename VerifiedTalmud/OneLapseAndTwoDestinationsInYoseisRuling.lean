import VerifiedTalmud.Catalog
/-! 55b:6. Read with 56a.1. For the two transfers described there, Yosei also requires a single destination domain. Different numbers stand for distinct domains. Holding the quantities at the stated halves, the destination comparison determines whether they combine. -/
namespace Talmud.OneLapseAndTwoDestinationsInYoseisRuling
open Catalog

def words : List String := ["רבי", "יוסי", "אומר", "בהעלם", "אחד"]

abbrev combines128 (sameLapse : Bool) (first second : Nat) := sameLapse = true ∧ first = second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["רבי", "יוסי", "אומר", "בהעלם", "אחד"]) ∧
    (combines128 true 1 1 ∧ ¬ combines128 true 1 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 2 = ["בהעלם", "אחד"]) ∧
    (combines128 true a b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  simp [combines128]

end Talmud.OneLapseAndTwoDestinationsInYoseisRuling
