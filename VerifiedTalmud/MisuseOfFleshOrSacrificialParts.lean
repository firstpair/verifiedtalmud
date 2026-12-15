import VerifiedTalmud.Catalog
/-! 9a:9–10. The first flag marks a burnt offering, the second its flesh as against its hide. After the blood is sprinkled there is no misuse of the hides, but there is of the flesh. The flags are as before. For the sin offering, guilt offering and communal peace offerings, there is no misuse of the flesh but there is of the sacrificial parts. -/
namespace Talmud.MisuseOfFleshOrSacrificialParts
open Catalog

def paragraph9 : List String := ["העולה", "מועלין", "בה", "משהוקדשה", "נשחטה", "הוכשרה", "ליפסל", "בטבול", "יום", "ובמחוסר", "כפורים", "ובלינה", "משנזרק", "דמה", "חייבין", "עליה", "משום", "פיגול", "נותר", "וטמא", "ואין", "מועלין", "בעורות", "אבל", "מועלין", "בבשר", "עד", "שתצא", "לבית", "הדשן"]
def paragraph10 : List String := ["חטאת", "ואשם", "וזבחי", "שלמי", "ציבור", "מועלין", "בהן", "משהוקדשו", "נשחטו", "הוכשרו", "ליפסל", "בטבול", "יום", "ובמחוסר", "כפורים", "ובלינה", "נזרק", "דמן", "חייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא", "אין", "מועלין", "בבשר", "אבל", "מועלין", "באימוריהן", "עד", "שיצאו", "לבית", "הדשן"]

def words : List String := paragraph9 ++ paragraph10
abbrev misuse (burntOffering isFlesh : Bool) : Bool := if burntOffering then isFlesh else !isFlesh

theorem textualCase (f : Bool) :
    ((words.drop 20).take 6 = ["ואין", "מועלין", "בעורות", "אבל", "מועלין", "בבשר"]) ∧
    (misuse true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 54).take 6 = ["אין", "מועלין", "בבשר", "אבל", "מועלין", "באימוריהן"]) ∧
    (misuse false f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MisuseOfFleshOrSacrificialParts
