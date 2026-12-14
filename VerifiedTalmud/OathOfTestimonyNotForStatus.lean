import VerifiedTalmud.Catalog
/-! 33b:5–6. The oath of testimony applies to a monetary claim; priestly status is not one. The first flag marks a monetary claim, the second a capital case. The act carries the death penalty, so no money is owed. -/
namespace Talmud.OathOfTestimonyNotForStatus
open Catalog

def paragraph5 : List String := ["מתני׳", "משביע", "אני", "עליכם", "אם", "לא", "תבואו", "ותעידו", "שאני", "כהן", "שאני", "לוי", "שאיני", "בן", "גרושה", "שאיני", "בן", "חלוצה", "שאיש", "פלוני", "כהן", "שאיש", "פלוני", "לוי", "שאינו", "בן", "גרושה", "שאינו", "בן", "חלוצה", "שאנס"]
def paragraph6 : List String := ["איש", "פלוני", "את", "בתו", "ופתה", "את", "בתו", "ושחבל", "בי", "בני", "ושחבל", "בי", "חבירי", "שהדליק", "גדישי", "בשבת", "הרי", "אלו", "פטורין:"]

def words : List String := paragraph5 ++ paragraph6
abbrev witnessesLiable (monetaryClaim capital : Bool) := monetaryClaim && !capital

theorem textualCase (c : Bool) :
    ((words.drop 8).take 4 = ["שאני", "כהן", "שאני", "לוי"]) ∧
    (witnessesLiable false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    ((words.drop 44).take 3 = ["שהדליק", "גדישי", "בשבת"]) ∧
    (witnessesLiable m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OathOfTestimonyNotForStatus
