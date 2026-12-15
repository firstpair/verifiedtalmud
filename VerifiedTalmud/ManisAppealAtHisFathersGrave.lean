import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 23b:11. The preceding narrative and aligned edition identify Mani as Rabbi Yona’s son. Count the vocative in this paragraph. Read the final four words as the undertaking to cease troubling Mani. -/
namespace Talmud.ManisAppealAtHisFathersGrave
open Catalog

def words : List String := ["ותו", "רבי", "מני", "בריה", "הוו", "קא", "מצערי", "ליה", "דבי", "נשיאה", "אישתטח", "על", "קברא", "דאבוה", "אמר", "ליה", "אבא", "אבא", "הני", "מצערו", "לי", "יומא", "חד", "הוו", "קא", "חלפי", "התם", "אינקוט", "כרעא", "דסוסוותייהו", "עד", "דקבילו", "עלייהו", "דלא", "קא", "מצערו", "ליה"]

abbrev appellant := «rabbi-mani-son-of-yonah»
abbrev appeals := words.filter (· == "אבא")
abbrev ending := words.reverse.take 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mani-son-of-yonah» then decide ((words.drop 1).take 2 = ["רבי", "מני"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-mani-son-of-yonah» = true ∧
     (words.drop 1).take 3 = ["רבי", "מני", "בריה"] ∧
     (words.drop 10).take 4 = ["אישתטח", "על", "קברא", "דאבוה"] ∧
     (words.drop 16).take 5 = ["אבא", "אבא", "הני", "מצערו", "לי"]) ∧
    (appellant = «rabbi-mani-son-of-yonah» ∧ appeals.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-mani-son-of-yonah» = true ∧
     (words.drop 27).take 10 = ["אינקוט", "כרעא", "דסוסוותייהו", "עד", "דקבילו", "עלייהו", "דלא", "קא", "מצערו", "ליה"]) ∧
    (ending.reverse = ["דלא","קא","מצערו","ליה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManisAppealAtHisFathersGrave
