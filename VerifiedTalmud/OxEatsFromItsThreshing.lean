import VerifiedTalmud.Catalog
/-! 62a:1–2. The first flag marks one who steals, the second one who rules for herself that it is permitted. One who knowingly steals would surely also exchange produce. Rav Yosef says she rules for herself that the ox eats from its own threshing, so taking food is not stealing in her eyes and the inference does not follow. -/
namespace Talmud.OxEatsFromItsThreshing
open Catalog

def paragraph1 : List String := ["נותנת", "לה", "ואוכלת", "השתא", "מיגנב", "גנבא", "חלופי", "לא", "מיחלפא"]
def paragraph2 : List String := ["אמר", "רב", "יוסף", "התם", "נמי", "מוריא", "ואמרה", "תורא", "מדישיה", "קאכיל"]

def words : List String := paragraph1 ++ paragraph2
abbrev wouldExchange (steals permitsHerself : Bool) : Bool := steals && !permitsHerself

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 9).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 6 = ["השתא", "מיגנב", "גנבא", "חלופי", "לא", "מיחלפא"]) ∧
    (wouldExchange true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 16).take 3 = ["תורא", "מדישיה", "קאכיל"]) ∧
    (wouldExchange s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OxEatsFromItsThreshing
