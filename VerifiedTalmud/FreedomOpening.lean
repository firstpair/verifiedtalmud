import VerifiedTalmud.Catalog
/-! 116a:11–12. Compare the opening chosen after Daru answers with the two proposed openings. -/
namespace Talmud.FreedomOpening
open Catalog

def views : List String := ["מתחיל", "בגנות", "ומסיים", "בשבח:", "מאי", "בגנות", "רב", "אמר", "מתחלה", "עובדי", "עבודת", "גלולים", "היו", "אבותינו", "[ושמואל]", "אמר", "עבדים", "היינו"]
def exchange : List String := ["אמר", "ליה", "רב", "נחמן", "לדרו", "עבדיה", "עבדא", "דמפיק", "ליה", "מריה", "לחירות", "ויהיב", "ליה", "כספא", "ודהבא", "מאי", "בעי", "למימר", "ליה", "אמר", "ליה", "בעי", "לאודויי", "ולשבוחי", "א\"ל", "פטרתן", "מלומר", "מה", "נשתנה", "פתח", "ואמר", "עבדים", "היינו:"]

def startOf (p : Person) :=
  if p = «rav» then (views.drop 8).take 6
  else if p = «shmuel-(amora)» then views.drop 16
  else if p = «rav-nachman-b-yaakov» then exchange.drop 31 else []
theorem raw : startOf «shmuel-(amora)» = ["עבדים","היינו"] ∧ startOf «rav-nachman-b-yaakov» = ["עבדים","היינו:"] ∧
    views[14]? = some "[ושמואל]" ∧ (exchange.drop 22).take 2 = ["לאודויי","ולשבוחי"] := by decide
def opening (p : Person) := (startOf p).map fun w => if w = "היינו:" then "היינו" else w
theorem selection : opening «rav-nachman-b-yaakov» = opening «shmuel-(amora)» ∧ opening «rav-nachman-b-yaakov» ≠ opening «rav» := by decide
theorem criterion (p : Person) (h : p = «rav» ∨ p = «shmuel-(amora)») : opening p = opening «rav-nachman-b-yaakov» ↔ p = «shmuel-(amora)» := by
  rcases h with rfl | rfl <;> decide

end Talmud.FreedomOpening
