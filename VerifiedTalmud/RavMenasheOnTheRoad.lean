import VerifiedTalmud.Catalog
/-! 25b:11. Separate the traveler’s name from the verbal phrase. Check whether anything follows the two-word motion phrase on this side of the page. -/
namespace Talmud.RavMenasheOnTheRoad
open Catalog

def words : List String := ["רב", "מנשה", "הוה", "אזל"]

abbrev traveller := words.take 2
abbrev journey := words.drop 2

def inPassage (p : Person) : Bool :=
  if p = «rav-menashe» then decide ((words.drop 0).take 2 = ["רב", "מנשה"]) else
  false

theorem textualCase  :
    (inPassage «rav-menashe» = true ∧
     (words.drop 0).take 4 = ["רב", "מנשה", "הוה", "אזל"]) ∧
    (traveller = ["רב","מנשה"] ∧ journey = ["הוה","אזל"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-menashe» = true ∧
     (words.drop 2).take 2 = ["הוה", "אזל"]) ∧
    (journey.drop 2 = [] ∧ traveller ++ journey = words) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavMenasheOnTheRoad
