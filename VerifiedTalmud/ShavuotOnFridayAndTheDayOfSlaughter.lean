import VerifiedTalmud.Catalog
/-! 17a:3–4. The first flag says the ruling follows Beit Hillel, the second that Shavuot itself fell on Shabbat. Beit Shammai have a day of slaughter after Shabbat when Shavuot falls on Friday; Beit Hillel do not; both agree when Shavuot falls on Shabbat. The first flag says the day of slaughter fell on Sunday, the second that the day is otherwise festive. On that Sunday he does not dress in his vestments, so as not to support those who say Shavuot always falls after Shabbat. -/
namespace Talmud.ShavuotOnFridayAndTheDayOfSlaughter
open Catalog

def paragraph3 : List String := ["עצרת", "שחל", "להיות", "בערב", "שבת", "ב\"ש", "אומרים", "יום", "טבוח", "אחר", "השבת", "ובית", "הלל", "אומרים", "אין", "יום", "טבוח", "אחר", "השבת", "ומודים", "שאם", "חלה", "להיות", "בשבת", "שיום", "טבוח", "אחר", "השבת"]
def paragraph4 : List String := ["אין", "כהן", "גדול", "מתלבש", "בכליו", "ומותרין", "בהספד", "ובתענית", "שלא", "לקיים", "דברי", "האומרין", "עצרת", "אחר", "השבת:"]

def words : List String := paragraph3 ++ paragraph4
abbrev slaughterAfterShabbat (hillel onShabbat : Bool) : Bool := onShabbat || !hillel
abbrev priestInVestments (slaughterOnSunday festivalDay : Bool) : Bool := festivalDay && !slaughterOnSunday

theorem textualCase (h : Bool) :
    ((words.drop 11).take 8 = ["ובית", "הלל", "אומרים", "אין", "יום", "טבוח", "אחר", "השבת"]) ∧
    (slaughterAfterShabbat h true = true ∧ slaughterAfterShabbat true false = false ∧ slaughterAfterShabbat false false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f : Bool) :
    ((words.drop 28).take 5 = ["אין", "כהן", "גדול", "מתלבש", "בכליו"]) ∧
    (priestInVestments true f = false ∧ priestInVestments false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ShavuotOnFridayAndTheDayOfSlaughter
