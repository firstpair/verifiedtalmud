import VerifiedTalmud.Catalog
/-! 59a:6. Shmuel rules that the halakha follows Rabbi Yoḥanan the Cobbler. On Rabbi Yoḥanan the Cobbler’s view (as the English explains) the husband may not consecrate her earnings, which have not yet come into being. The first flag marks earnings already in existence, the second the husband’s ownership; earnings not yet in existence cannot be consecrated. -/
namespace Talmud.HalakhaLikeTheCobbler
open Catalog

def words : List String := ["אמר", "שמואל", "הלכה", "כרבי", "יוחנן", "הסנדלר"]

abbrev mayConsecrate (inExistence husbandOwns : Bool) : Bool := inExistence && husbandOwns
abbrev halakhaFollows (decider : Person) : Person := if decider = «shmuel-(amora)» then «rabbi-yohanan-hasandlar» else decider

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-yohanan-hasandlar» then decide ((words.drop 3).take 3 = ["כרבי", "יוחנן", "הסנדלר"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yohanan-hasandlar» = true ∧
     (words.drop 2).take 4 = ["הלכה", "כרבי", "יוחנן", "הסנדלר"]) ∧
    (halakhaFollows «shmuel-(amora)» = «rabbi-yohanan-hasandlar») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yohanan-hasandlar» = true ∧
     (words.drop 0).take 3 = ["אמר", "שמואל", "הלכה"]) ∧
    (mayConsecrate false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HalakhaLikeTheCobbler
