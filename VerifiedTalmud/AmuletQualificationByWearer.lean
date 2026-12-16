import VerifiedTalmud.Catalog
/-! 53b:2–4. Use separate proof of efficacy by wearer in the Sabbath carrying discussion. Only human use is established in the proposed case. With equal evidence the two results coincide. The comparative stringency is assigned to the sandal. -/
namespace Talmud.AmuletQualificationByWearer
open Catalog

def paragraph2 : List String := ["אמר", "מר", "ולא", "בקמיע", "אע\"פ", "שהוא", "מומחה", "והא", "אנן", "תנן", "ולא", "בקמיע", "שאינו", "מומחה", "הא", "מומחה", "שפיר", "דמי", "ה\"נ", "שאינו", "מומחה"]
def paragraph3 : List String := ["והא", "אע\"פ", "שהוא", "מומחה", "קתני", "מומחה", "לאדם", "ואינו", "מומחה", "לבהמה", "ומי", "איכא", "מומחה", "לאדם", "ולא", "הוי", "מומחה", "לבהמה", "אין", "אדם", "דאית", "ליה", "מזלא", "מסייע", "ליה", "בהמה", "דלית", "לה", "מזלא", "לא", "מסייע", "לה"]
def paragraph4 : List String := ["אי", "הכי", "מאי", "זה", "חומר", "בבהמה", "מבאדם", "מי", "סברת", "אקמיע", "קאי", "אסנדל", "קאי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fit134 (person humanProof animalProof : Bool) := if person then humanProof else animalProof

theorem textualCase  :
    ((words.drop 14).take 4 = ["הא", "מומחה", "שפיר", "דמי"] ∧
     (words.drop 26).take 5 = ["מומחה", "לאדם", "ואינו", "מומחה", "לבהמה"]) ∧
    (fit134 true true false = true ∧ fit134 false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 60).take 6 = ["מי", "סברת", "אקמיע", "קאי", "אסנדל", "קאי"]) ∧
    (fit134 true e e = fit134 false e e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AmuletQualificationByWearer
