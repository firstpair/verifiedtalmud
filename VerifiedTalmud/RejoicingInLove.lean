import VerifiedTalmud.Catalog
/-! 66b:4–5. Rejoice in love. Wings rejoice. -/
namespace Talmud.RejoicingInLove
open Catalog

def paragraph4 : List String := ["ואומר", "(משלי", "ז,", "יח)", "נתעלסה", "באהבים", "נשא", "ונתן", "ונעלה", "ונשמח", "ונתחטא", "באהבים"]
def paragraph5 : List String := ["ואומר", "(איוב", "לט,", "יג)", "כנף", "רננים", "נעלסה", "נושא", "עולה", "ונתחטא"]

def words : List String := paragraph4 ++ paragraph5
abbrev verses4902 : Nat := 2

theorem textualCase  :
    ((words.drop 4).take 2 = ["נתעלסה", "באהבים"]) ∧
    (verses4902 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 3 = ["כנף", "רננים", "נעלסה"]) ∧
    (verses4902 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RejoicingInLove
