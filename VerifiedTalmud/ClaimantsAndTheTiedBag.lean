import VerifiedTalmud.Catalog
/-! 9a:1–5. First flag: he has taken possession (by walking its boundaries); second: the land was sold with a guarantee; third: the first version of the Gemara. Before possession he may retract; after it, a sale without a guarantee binds him, like a tied bag he accepted. The parties are the placeholders Reuven and Shimon, not catalog persons. The same flags. The first version lets him retract when there is a guarantee; others say even then he cannot, since the seller may say: show me the authorization of seizure and I will pay. -/
namespace Talmud.ClaimantsAndTheTiedBag
open Catalog

def paragraph1 : List String := ["ויצאו", "עליה", "עסיקין", "עד", "שלא", "החזיק", "בה", "יכול", "לחזור", "בו", "משהחזיק", "בה", "אין", "יכול", "לחזור", "בו"]
def paragraph2 : List String := ["מ\"ט", "דאמר", "ליה", "חייתא", "דקטרי", "סברת", "וקבלת"]
def paragraph3 : List String := ["מאימת", "הואי", "חזקה", "מכי", "דייש", "אמצרי"]
def paragraph4 : List String := ["ודוקא", "שלא", "באחריות", "אבל", "באחריות", "לא"]
def paragraph5 : List String := ["ואיכא", "דאמרי", "אפי'", "באחריות", "נמי", "דאמר", "ליה", "אחוי", "טירפך", "ואשלם", "לך"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev canRetract (possessed guaranteed firstVersion : Bool) : Bool := !possessed || (guaranteed && firstVersion)

theorem textualCase (g f : Bool) :
    ((words.drop 10).take 6 = ["משהחזיק", "בה", "אין", "יכול", "לחזור", "בו"]) ∧
    (canRetract false g f = true ∧ canRetract true false f = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases f <;> decide

theorem consequence (t f : Bool) :
    ((words.drop 35).take 5 = ["ואיכא", "דאמרי", "אפי'", "באחריות", "נמי"]) ∧
    (canRetract true true true = true ∧ canRetract true true false = false ∧ canRetract false t f = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

end Talmud.ClaimantsAndTheTiedBag
