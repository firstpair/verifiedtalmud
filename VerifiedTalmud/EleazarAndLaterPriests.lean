import VerifiedTalmud.Catalog
/-! 42b:9–10, 42b:11. Apply Ulla’s alternating scope to the first animal delivered to Eleazar. Restrict the domain of the later test to priests and leave the two readings separate. Use the analogy to require a High Priest for later generations in one reading. Precisely ordinary priests distinguish it from the alternative. -/
namespace Talmud.EleazarAndLaterPriests
open Catalog

def paragraph9 : List String := ["אמר", "עולא", "כל", "הפרשה", "כולה", "משמע", "מוציא", "מיד", "משמע", "ומשמע", "ממילא"]
def paragraph10 : List String := ["(במדבר", "יט,", "ג)", "ונתתם", "אותה", "אל", "אלעזר", "הכהן", "אותה", "לאלעזר", "ולא", "לדורות", "לאלעזר", "איכא", "דאמרי", "לדורות", "בכהן", "גדול", "ואיכא", "דאמרי", "לדורות", "בכהן", "הדיוט"]
def paragraph11 : List String := ["בשלמא", "למ\"ד", "לדורות", "בכהן", "הדיוט", "שפיר", "אלא", "למאן", "דאמר", "לדורות", "בכהן", "גדול", "מנא", "ליה", "גמר", "חוקה", "חוקה", "מיום", "הכפורים"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11

def qualified (first elazar high requireHigh : Bool) :=
  if first then elazar else (!requireHigh || high)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «elazar» then decide ((words.drop 16).take 3 = ["אל", "אלעזר", "הכהן"]) else
  false

theorem changeOfSubject (e h : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «elazar» = true ∧
     (words.drop 5).take 4 = ["משמע", "מוציא", "מיד", "משמע"] ∧
     (words.drop 19).take 5 = ["אותה", "לאלעזר", "ולא", "לדורות", "לאלעזר"]) ∧
    (qualified true e h false = e ∧ qualified true e h true = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

theorem analogyToTheDay (e h : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 43).take 8 = ["לדורות", "בכהן", "גדול", "מנא", "ליה", "גמר", "חוקה", "חוקה"]) ∧
    (qualified false e h true ≠ qualified false e h false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

end Talmud.EleazarAndLaterPriests
