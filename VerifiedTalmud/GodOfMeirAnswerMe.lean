import VerifiedTalmud.Catalog
/-! 18b:2–4. He called “God of Meir, answer me”, and the invocation worked through Rabbi Meir’s merit; the story needs both. Some say because of this incident, some because of the incident of Beruria; either explanation suffices. Elijah appears as one account of his escape. -/
namespace Talmud.GodOfMeirAnswerMe
open Catalog

def paragraph2 : List String := ["לסוף", "אשתמע", "מילתא", "בי", "מלכא", "אתיוה", "אסקוה", "לזקיפה", "אמר", "אלהא", "דמאיר", "ענני", "אחתוה", "אמרו", "ליה", "מאי", "האי", "אמר", "להו", "הכי", "הוה", "מעשה"]
def paragraph3 : List String := ["אתו", "חקקו", "לדמותיה", "דר'", "מאיר", "אפיתחא", "דרומי", "אמרי", "כל", "דחזי", "לפרצופא", "הדין", "לייתיה", "יומא", "חדא", "חזיוהי", "רהט", "אבתריה", "רהט", "מקמייהו", "על", "לבי", "זונות", "איכא", "דאמרי", "בשולי", "עובדי", "כוכבים", "חזא", "טמש", "בהא", "ומתק", "בהא", "איכא", "דאמרי", "אתא", "אליהו", "אדמי", "להו", "כזונה", "כרכתיה", "אמרי", "חס", "ושלום", "אי", "ר'", "מאיר", "הוה", "לא", "הוה", "עביד", "הכי"]
def paragraph4 : List String := ["קם", "ערק", "אתא", "לבבל", "איכא", "דאמרי", "מהאי", "מעשה", "ואיכא", "דאמרי", "ממעשה", "דברוריא:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev spared (invoked meritOfMeir : Bool) : Bool := invoked && meritOfMeir
abbrev fled (thisIncident beruriaIncident : Bool) : Bool := thisIncident || beruriaIncident

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 25).take 2 = ["דר'", "מאיר"]) else
  if p = «elijah» then decide ((words.drop 57).take 2 = ["אתא", "אליהו"]) else
  if p = «beruriah» then decide ((words.drop 85).take 1 = ["דברוריא:"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «elijah» = true ∧
     inPassage «beruriah» = true ∧
     (words.drop 8).take 5 = ["אמר", "אלהא", "דמאיר", "ענני", "אחתוה"]) ∧
    (spared true true = true ∧ spared false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (t b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «elijah» = true ∧
     inPassage «beruriah» = true ∧
     (words.drop 74).take 4 = ["קם", "ערק", "אתא", "לבבל"]) ∧
    (fled true b = true ∧ fled t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

end Talmud.GodOfMeirAnswerMe
