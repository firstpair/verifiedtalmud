import VerifiedTalmud.Catalog
/-! 95b:11–12. The first flag marks the view that the oven sanctifies the loaves. Only then does baking on a weekday leave sanctified bread overnight. True records a weekday and false the Sabbath, as each view is stated. -/
namespace Talmud.ShewbreadBakingDay
open Catalog

def paragraph11 : List String := ["רבי", "יהודה", "סבר", "בחול", "אשכחינהו", "דקא", "אפו", "ליה", "אמר", "להו", "דרך", "חול", "קא", "אפיתו", "ליה", "אף", "כי", "היום", "יקדש", "בכלי", "איפסיל", "ליה", "בלינה"]
def paragraph12 : List String := ["רבי", "שמעון", "סבר", "בשבת", "אשכחינהו", "דקא", "אפו", "ליה", "אמר", "להו", "לא", "דרך", "חול", "בעיתו", "למיעבדיה", "מידי", "תנור", "מקדש", "שלחן", "הוא", "דמקדש"]

def words : List String := paragraph11 ++ paragraph12
abbrev disqualifiedOvernight (ovenSanctifies bakedOnWeekday : Bool) := ovenSanctifies && bakedOnWeekday
abbrev foundOnWeekday (p : Person) : Option Bool := if p = «rabbi-yehudah-b-ilai» then some true else if p = «shimon-bar-yochai» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["רבי", "יהודה", "סבר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 23).take 3 = ["רבי", "שמעון", "סבר"]) else
  false

theorem textualCase (o w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 3 = ["איפסיל", "ליה", "בלינה"]) ∧
    (disqualifiedOvernight o w = true ↔ o = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 26).take 2 = ["בשבת", "אשכחינהו"]) ∧
    (foundOnWeekday «rabbi-yehudah-b-ilai» = some true ∧ foundOnWeekday «shimon-bar-yochai» = some false ∧ disqualifiedOvernight false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShewbreadBakingDay
