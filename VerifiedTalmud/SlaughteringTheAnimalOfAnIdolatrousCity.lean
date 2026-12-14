import VerifiedTalmud.Catalog
/-! 112a:15. For an ordinary animal slaughter decides purity; for the animal of the idolatrous city the verse says “by the sword”, and the dilemma is whether slaughter then helps. The model gives no answer there. It stands unresolved (teiku), so the model records no ruling for that case. -/
namespace Talmud.SlaughteringTheAnimalOfAnIdolatrousCity
open Catalog

def words : List String := ["בעי", "רב", "חסדא", "בהמת", "עיר", "הנדחת", "מהו", "דתיתהני", "בה", "שחיטה", "לטהרה", "מידי", "נבילה", "לפי", "חרב", "אמר", "רחמנא", "לא", "שנא", "שחטה", "משחט", "לא", "שנא", "קטלא", "מקטל", "או", "דלמא", "כיון", "דשחטה", "מהניא", "לה", "שחיטה", "מאי", "תיקו"]

abbrev ruling (idolatrousCity slaughtered : Bool) : Option Bool := if idolatrousCity then none else some slaughtered

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["בעי", "רב", "חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 13).take 8 = ["לפי", "חרב", "אמר", "רחמנא", "לא", "שנא", "שחטה", "משחט"]) ∧
    (ruling true s = none ∧ ruling false true = some true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 32).take 2 = ["מאי", "תיקו"]) ∧
    (ruling true true = none ∧ ruling true false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughteringTheAnimalOfAnIdolatrousCity
