import VerifiedTalmud.Catalog
/-! 9b:2–4. The cited concern is delay before going to court. Model the proposed opening claim and the alternative blood claim as competing explanations, without endorsing either as factual evidence. Limit possible explanations to the two mentioned. The alternative defeats a unique inference. -/
namespace Talmud.TwoComplaintsAndTheWednesdayInference
open Catalog

def paragraph2 : List String := ["אמר", "אביי", "אף", "אנן", "נמי", "תנינא", "בתולה", "נשאת", "ליום", "הרביעי", "ליום", "רביעי", "אין", "ליום", "חמישי", "לא", "מאי", "טעמא", "משום", "איקרורי", "דעתא"]
def paragraph3 : List String := ["ולמאי", "אי", "למיתב", "לה", "כתובה", "ניתיב", "לה", "אלא", "לאוסרה", "עליו", "ודקא", "טעין", "טענה"]
def paragraph4 : List String := ["מאי", "לאו", "דקטעין", "טענת", "פתח", "פתוח", "לא", "דקטעין", "טענת", "דמים"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev explainsUrgency (opening blood : Bool) := opening || blood

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 10 = ["אמר", "אביי", "אף", "אנן", "נמי", "תנינא", "בתולה", "נשאת", "ליום", "הרביעי"] ∧
     (words.drop 18).take 3 = ["משום", "איקרורי", "דעתא"] ∧
     (words.drop 40).take 4 = ["לא", "דקטעין", "טענת", "דמים"]) ∧
    (explainsUrgency true false = explainsUrgency false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 34).take 10 = ["מאי", "לאו", "דקטעין", "טענת", "פתח", "פתוח", "לא", "דקטעין", "טענת", "דמים"]) ∧
    ((∀ a : Bool, explainsUrgency a b = true → a = true) ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoComplaintsAndTheWednesdayInference
