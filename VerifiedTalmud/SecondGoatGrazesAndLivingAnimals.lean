import VerifiedTalmud.Catalog
/-! 23a:11–12. The flag marks a communal offering. A communal sin offering is not left to die; an individual’s would be. The first flag marks a living animal, the second that it was lost. Living animals are not rejected; the one left over is like a sin offering set aside to be lost. -/
namespace Talmud.SecondGoatGrazesAndLivingAnimals
open Catalog

def paragraph11 : List String := ["תנן", "השני", "ירעה", "עד", "שיסתאב", "וימכר", "ויפלו", "דמיו", "לנדבה", "שאין", "חטאת", "ציבור", "מתה", "הא", "דיחיד", "מתה"]
def paragraph12 : List String := ["ואמר", "רב", "בעלי", "חיים", "אינן", "נידחין", "כשהוא", "מתכפר", "בשני", "שבזוג", "ראשון", "מתכפר", "ואידך", "בתרא", "הוה", "ליה", "כמפריש", "לאיבוד", "וטעמא", "דציבור", "הא", "דיחיד", "מתה"]

def words : List String := paragraph11 ++ paragraph12
abbrev dies (communal : Bool) : Bool := !communal
abbrev rejected (living : Bool) (lost : Bool) : Bool := !living || lost

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 16).take 2 = ["ואמר", "רב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 9).take 4 = ["שאין", "חטאת", "ציבור", "מתה"]) ∧
    (dies c = !c ∧ rejected true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 16).take 6 = ["ואמר", "רב", "בעלי", "חיים", "אינן", "נידחין"]) ∧
    (rejected true l = l ∧ rejected false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SecondGoatGrazesAndLivingAnimals
