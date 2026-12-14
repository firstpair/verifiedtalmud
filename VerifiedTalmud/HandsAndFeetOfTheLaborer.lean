import VerifiedTalmud.Catalog
/-! 91b:4–5. The flags mark work with the hands, work with the feet, and the view of Rabbi Yosei son of Rabbi Yehuda. He lets the laborer eat only when he works with both hands and feet. The verse “When you come into your neighbor’s vineyard” names no particular task, so any labor suffices: hands alone or feet alone. -/
namespace Talmud.HandsAndFeetOfTheLaborer
open Catalog

def paragraph4 : List String := ["מתני׳", "היה", "עושה", "בידיו", "אבל", "לא", "ברגליו", "ברגליו", "אבל", "לא", "בידיו", "אפילו", "בכתיפו", "הרי", "זה", "אוכל", "ר'", "יוסי", "ברבי", "יהודה", "אומר", "עד", "שיעשה", "בידיו", "וברגליו"]
def paragraph5 : List String := ["גמ׳", "מ\"ט", "(דברים", "כג,", "כה)", "כי", "תבא", "בכרם", "רעך", "בכל", "מאי", "דעביד"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayEat (hands feet yoseView : Bool) := if yoseView then hands && feet else hands || feet

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 16).take 5 = ["ר'", "יוסי", "ברבי", "יהודה", "אומר"]) else
  false

theorem textualCase (h f : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 21).take 4 = ["עד", "שיעשה", "בידיו", "וברגליו"]) ∧
    (mayEat h f true = true ↔ h = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem consequence (h f : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 34).take 3 = ["בכל", "מאי", "דעביד"]) ∧
    (mayEat h f false = true ↔ h = true ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

end Talmud.HandsAndFeetOfTheLaborer
