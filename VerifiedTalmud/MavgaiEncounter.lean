import VerifiedTalmud.Catalog
/-! 64b:5–6. The passing traveler is addressed by name before answering the question about his name. -/
namespace Talmud.MavgaiEncounter
open Catalog

def walk : List String := ["ודרך", "מיל", "מפיגה", "היין", "והתניא", "מעשה", "בר\"ג", "שהיה", "רוכב", "על", "החמור", "והיה", "מהלך", "מעכו", "לכזיב", "והיה", "רבי", "אילעאי", "מהלך", "אחריו", "מצא", "גלוסקין", "בדרך", "אמר", "לו", "אילעאי", "טול", "גלוסקין", "מן", "הדרך", "מצא", "נכרי", "אחד", "אמר", "לו", "מבגאי", "טול", "גלוסקין", "הללו", "מאילעאי"]
def answer : List String := ["ניטפל", "לו", "ר'", "אילעאי", "אמר", "לו", "מהיכן", "אתה", "אמר", "לו", "מעיירות", "של", "בורגנין", "ומה", "שמך", "מבגאי", "שמני", "כלום", "היכירך", "רבן", "גמליאל", "מעולם", "אמר", "לו", "לאו"]

def address (p : Person) := if p = «rabban-gamliel» then walk[35]? else none
theorem matchName : address «rabban-gamliel» = some "מבגאי" ∧ address «rabban-gamliel» = answer[15]? ∧
    answer[24]? = some "לאו" := by decide
theorem repeated : ((walk ++ answer).filter (fun w => some w == address «rabban-gamliel»)).length = 2 ∧
    answer[19]? = some "רבן" ∧ answer[20]? = some "גמליאל" := by decide
theorem order : ((List.range (walk ++ answer).length).filter
    (fun i => (walk ++ answer)[i]? == address «rabban-gamliel»)) = [35,55] := by decide

end Talmud.MavgaiEncounter
