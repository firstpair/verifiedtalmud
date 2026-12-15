import VerifiedTalmud.Catalog
/-! 6b:15. The flags mark that the verse adds “unto the Lord” and that the animal is for the altar. Had the verse said only “offering”, animals consecrated for Temple upkeep, also called an offering, would be included. Temple upkeep items are called an offering (Numbers 31:50), so the added words are needed to limit liability to what is for the altar. -/
namespace Talmud.UntoTheLordExcludesTempleUpkeep
open Catalog

def words : List String := ["ולה'", "לרבות", "הוא", "והתניא", "אי", "(ויקרא", "יז,", "ד)", "קרבן", "שומע", "אני", "אף", "קדשי", "בדק", "הבית", "שנקראו", "קרבן", "כענין", "שנאמר", "(במדבר", "לא,", "נ)", "ונקרב", "את", "קרבן", "ה'"]

abbrev included (lordsWord forAltar : Bool) : Bool := !lordsWord || forAltar

theorem textualCase  :
    ((words.drop 8).take 7 = ["קרבן", "שומע", "אני", "אף", "קדשי", "בדק", "הבית"]) ∧
    (included false false = true ∧ included false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["שנקראו", "קרבן", "כענין", "שנאמר"]) ∧
    (included true false = false ∧ included true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntoTheLordExcludesTempleUpkeep
