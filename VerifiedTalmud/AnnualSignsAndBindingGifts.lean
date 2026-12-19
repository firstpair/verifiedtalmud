import VerifiedTalmud.Catalog
/-! 147b:1, 147b:4. Take Rav Zevid’s two expected weather extremes as inputs. A high priest tailoring a petition to counter the expected extreme makes distinct requests. The test concerns use of a sign, without assessing its predictive force. Rav Naḥman reconciles a rabbinic deathbed gift with Shmuel’s exception to ordinary assignment. A rabbinic transfer given the force of Torah law blocks forgiveness just as effectively in this test. -/
namespace Talmud.AnnualSignsAndBindingGifts
open Catalog

def paragraph1 : List String := ["לתפלתו", "של", "כהן", "גדול"]
def paragraph4 : List String := ["אי", "אמרת", "בשלמא", "דאורייתא", "משום", "הכי", "אינו", "יכול", "למחול", "אלא", "אי", "אמרת", "דרבנן", "היא", "אמאי", "אינו", "יכול", "למחול", "אינה", "של", "תורה", "ועשאוה", "כשל", "תורה"]

def words : List String := paragraph1 ++ paragraph4
def context147ap16 : List String := ["תניא", "אבא", "שאול", "אומר", "יום", "טוב", "של", "עצרת", "ברור", "סימן", "יפה", "לכל", "השנה", "כולה", "אמר", "רב", "זביד", "האי", "יומא", "קמא", "דריש", "שתא", "אי", "חמים", "כולה", "שתא", "חמימא", "אי", "קריר", "כולה", "שתא", "קרירא", "למאי", "נפקא", "מינה"]
def context147bp3 : List String := ["ומי", "אמר", "רב", "נחמן", "הכי", "והא", "אמר", "רב", "נחמן", "אע\"ג", "דאמר", "שמואל", "המוכר", "שטר", "חוב", "לחבירו", "וחזר", "ומחלו", "מחול", "ואפילו", "יורש", "מוחל", "מודה", "שמואל", "שאם", "נתנו", "במתנת", "שכיב", "מרע", "דאינו", "יכול", "למוחלו"]
def request (expectsHeat : Bool) := if expectsHeat then "relief from heat" else "relief from cold"
def canForgive (biblical reinforced : Bool) := !(biblical || reinforced)
def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((context147ap16.drop 14).take 3 = ["אמר", "רב", "זביד"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context147bp3.drop 1).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((context147bp3.drop 10).take 2 = ["דאמר", "שמואל"]) else
  false

theorem prayer  :
    (inPassage «rav-zevid» = true ∧
     (words.drop 0).take 4 = ["לתפלתו", "של", "כהן", "גדול"]) ∧
    (request true ≠ request false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem reinforcement  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 6 = ["אינה", "של", "תורה", "ועשאוה", "כשל", "תורה"]) ∧
    (((context147bp3.drop 24).take 8 = ["שאם", "נתנו", "במתנת", "שכיב", "מרע", "דאינו", "יכול", "למוחלו"]) ∧ (canForgive false true = canForgive true false ∧ canForgive false true = false ∧ canForgive false false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnnualSignsAndBindingGifts
