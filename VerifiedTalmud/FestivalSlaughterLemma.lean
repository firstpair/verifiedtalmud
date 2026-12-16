import VerifiedTalmud.Catalog
/-! 7b:15. The lemma names the wild animal and the bird before the discussion of covering blood. The Festival abbreviation precedes the omission marker. The lemma gives no decision here. -/
namespace Talmud.FestivalSlaughterLemma
open Catalog

def words : List String := ["השוחט", "חיה", "ועוף", "ביו\"ט", "וכו':"]

abbrev kinds522 := (words.drop 1).take 2
abbrev occasion522 := (words.drop 3).take 1

theorem textualCase  :
    ((words.drop 0).take 3 = ["השוחט", "חיה", "ועוף"]) ∧
    (kinds522 = ["חיה", "ועוף"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["ביו\"ט"]) ∧
    (occasion522 = ["ביו\"ט"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FestivalSlaughterLemma
