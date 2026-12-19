import VerifiedTalmud.Catalog
/-! 69b:5. On the wording “except the trees,” test a field with just ordinary trees, just palms or just vines. Assume specimens large enough for reservation. Check the priority inferred from the three two-kind fields in the next paragraph. Ordinary trees outrank both other classes and vines outrank palms. -/
namespace Talmud.WhichTreesTheSellerReserves
open Catalog

def words : List String := ["אמר", "ליה", "לבר", "מאילני", "אי", "אית", "ליה", "אילני", "לבר", "מאילני", "אי", "אית", "ליה", "דיקלי", "לבר", "מדיקלי", "אי", "אית", "ליה", "גופני", "לבר", "מגופני"]

def context69bp6 : List String := ["אילני", "וגופני", "לבר", "מאילני", "אילני", "ודיקלי", "לבר", "מאילני", "גופני", "ודיקלי", "לבר", "מגופני"]
inductive Crop where
  | tree | palm | vine
  deriving DecidableEq
def excepted (tree palm vine : Bool) :=
  if tree then some Crop.tree else if vine then some Crop.vine else
  if palm then some Crop.palm else none

theorem textualCase  :
    ((words.drop 4).take 6 = ["אי", "אית", "ליה", "אילני", "לבר", "מאילני"] ∧
     (words.drop 10).take 6 = ["אי", "אית", "ליה", "דיקלי", "לבר", "מדיקלי"] ∧
     (words.drop 16).take 6 = ["אי", "אית", "ליה", "גופני", "לבר", "מגופני"]) ∧
    (excepted true false false = some .tree ∧ excepted false true false = some .palm ∧ excepted false false true = some .vine) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["לבר", "מאילני"]) ∧
    (((context69bp6.drop 0).take 12 = ["אילני", "וגופני", "לבר", "מאילני", "אילני", "ודיקלי", "לבר", "מאילני", "גופני", "ודיקלי", "לבר", "מגופני"]) ∧ (excepted true true false = some .tree ∧ excepted true false true = some .tree ∧ excepted false true true = some .vine)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichTreesTheSellerReserves
