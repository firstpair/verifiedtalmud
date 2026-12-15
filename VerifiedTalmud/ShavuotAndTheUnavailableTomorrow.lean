import VerifiedTalmud.Catalog
/-! 17b:2–5. Compare their refusal of festival burnt offerings with a hypothetical permission only when the next day cannot be used. The ordinary case rules out limiting permission to a Friday festival immediately before Shabbat. -/
namespace Talmud.ShavuotAndTheUnavailableTomorrow
open Catalog

def paragraph2 : List String := ["תנן", "עצרת", "שחל", "להיות", "ערב", "שבת", "ב\"ש", "אומרים", "יום", "טבוח", "אחר", "השבת", "וב\"ה", "אומרים", "אין", "לה", "יום", "טבוח", "מאי", "לאו", "אין", "לה", "יום", "טבוח", "כלל", "לא", "שאינה", "צריכה", "יום", "טבוח"]
def paragraph3 : List String := ["ומאי", "קמ\"ל", "דמקרבינן", "ביומיה", "הא", "איפליגו", "בה", "חדא", "זימנא", "דתנן", "ב\"ש", "אומרים", "מביאין", "שלמים", "ואין", "סומכין", "עליהם", "אבל", "לא", "עולות", "וב\"ה", "אומרים", "מביאין", "שלמים", "ועולות", "וסומכין", "עליהם"]
def paragraph4 : List String := ["צריכא", "דאי", "אשמעינן", "בהא", "בהא", "קא", "אמרי", "ב\"ש", "משום", "דאפשר", "למחר", "אבל", "הכא", "אימא", "מודו", "להו", "לב\"ה"]
def paragraph5 : List String := ["ואי", "אשמעינן", "בהא", "בהא", "קאמרי", "ב\"ה", "משום", "דלא", "אפשר", "למחר", "אבל", "בהא", "אימא", "מודו", "לב\"ש", "צריכא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev festival (hillel _tomorrow : Bool) := hillel
abbrev compromise (tomorrow : Bool) := !tomorrow

theorem textualCase (t : Bool) :
    ((words.drop 1).take 5 = ["עצרת", "שחל", "להיות", "ערב", "שבת"] ∧
     (words.drop 25).take 5 = ["לא", "שאינה", "צריכה", "יום", "טבוח"] ∧
     (words.drop 65).take 3 = ["משום", "דאפשר", "למחר"]) ∧
    (festival false t ≠ compromise t ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 50).take 7 = ["וב\"ה", "אומרים", "מביאין", "שלמים", "ועולות", "וסומכין", "עליהם"] ∧
     (words.drop 80).take 4 = ["משום", "דלא", "אפשר", "למחר"]) ∧
    (festival true t ≠ compromise t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ShavuotAndTheUnavailableTomorrow
