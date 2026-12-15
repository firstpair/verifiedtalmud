import VerifiedTalmud.Catalog
/-! 14b:18–19. The first flag marks a domesticated animal, the second the view of the school of Levi. Levi’s collection subjects even an undomesticated animal to standing and valuation. The first flag marks the view of the Rabbis, the second an animal whose blemish preceded its consecration. The Gemara asks whether on their view such animals that died are redeemed. -/
namespace Talmud.UndomesticatedAnimalStoodAndValued
open Catalog

def paragraph18 : List String := ["וכן", "תנא", "דבי", "לוי", "במתניתיה", "אפילו", "חיה", "אפי'", "עוף", "והכתיב", "אותה", "אותה", "לתנא", "דבי", "לוי", "קשיא"]
def paragraph19 : List String := ["אבל", "רבנן", "דפליגי", "עליה", "דר\"ש", "מאי", "הכי", "נמי", "דאם", "מתו", "יפדו", "אי", "הכי"]

def words : List String := paragraph18 ++ paragraph19
abbrev standingAndValuation (domesticated leviSchool : Bool) : Bool := domesticated || leviSchool
abbrev redeemedAfterDeath (followsRabbis blemishFirst : Bool) : Bool := followsRabbis && blemishFirst

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 2).take 2 = ["דבי", "לוי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 5).take 2 = ["אפילו", "חיה"]) ∧
    (standingAndValuation false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (b : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 24).take 3 = ["דאם", "מתו", "יפדו"]) ∧
    (redeemedAfterDeath true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.UndomesticatedAnimalStoodAndValued
