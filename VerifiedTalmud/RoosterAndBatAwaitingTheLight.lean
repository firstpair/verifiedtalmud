import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 98b:17. The flags mark that the creature awaits the light and that light lets it see. The parable concerns two creatures both awaiting the light. Same flags. The light serves the rooster, but the bat, which does not see by it, gains nothing. -/
namespace Talmud.RoosterAndBatAwaitingTheLight
open Catalog

def words : List String := ["דרש", "רבי", "שמלאי", "מאי", "דכתיב", "(עמוס", "ה,", "יח)", "הוי", "המתאוים", "את", "יום", "ה'", "למה", "זה", "לכם", "יום", "ה'", "הוא", "חשך", "ולא", "אור", "משל", "לתרנגול", "ועטלף", "שהיו", "מצפין", "לאור", "א\"ל", "תרנגול", "לעטלף", "אני", "מצפה", "לאורה", "שאורה", "שלי", "היא", "ואתה", "למה", "לך", "אורה"]

abbrev benefits (awaits seesByLight : Bool) : Bool := awaits && seesByLight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simlai» then decide ((words.drop 2).take 1 = ["שמלאי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «amos» then decide ((words.drop 5).take 3 = ["(עמוס", "ה,", "יח)"]) else
  false

theorem textualCase (a s : Bool) :
    (participant «amos» = true) ∧
    ((inPassage «rabbi-simlai» = true ∧
     (words.drop 22).take 6 = ["משל", "לתרנגול", "ועטלף", "שהיו", "מצפין", "לאור"]) ∧
    (benefits a s = true → a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (a : Bool) :
    (participant «amos» = true) ∧
    ((inPassage «rabbi-simlai» = true ∧
     (words.drop 31).take 10 = ["אני", "מצפה", "לאורה", "שאורה", "שלי", "היא", "ואתה", "למה", "לך", "אורה"]) ∧
    (benefits a false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RoosterAndBatAwaitingTheLight
