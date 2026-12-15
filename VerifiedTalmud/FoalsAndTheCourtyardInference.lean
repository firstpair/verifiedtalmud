import VerifiedTalmud.Catalog
/-! 53a:12–15. Compare the initial broad inference with the restriction proposed in the answer. The cited exclusion concerns baskets on the public way. The reply confines the example to young foals needing relief. Model only what this citation supports. -/
namespace Talmud.FoalsAndTheCourtyardInference
open Catalog

def paragraph12 : List String := ["מיתיבי", "לא", "יצא", "הסוס", "בזנב", "שועל", "ולא", "בזהרורית", "שבין", "עיניו", "לא", "יצא", "הזב", "בכיס", "שלו", "ולא", "עזים", "בכיס", "שבדדיהן", "ולא", "פרה", "בחסום", "שבפיה", "ולא", "סייחים", "בטרסקלין", "שבפיהם", "לרה\"ר", "ולא", "בהמה", "בסנדל", "שברגליה", "ולא", "בקמיע", "אע\"פ", "שהוא", "מומחה", "וזו", "חומר", "בבהמה", "מבאדם"]
def paragraph13 : List String := ["אבל", "יוצא", "הוא", "באגד", "שעל", "גבי", "המכה", "ובקשישין", "שעל", "גבי", "השבר", "ובשיליא", "המדולדלת", "בה", ".", "ופוקקין", "לה", "זוג", "בצוארה", "ומטיילת", "עמו", "בחצר"]
def paragraph14 : List String := ["קתני", "מיהת", "ולא", "סייחין", "בטרסקלים", "שבפיהם", "לרה\"ר", "לרה\"ר", "הוא", "דלא", "הא", "בחצר", "שפיר", "דמי", "מאי", "לאו", "בגדולים", "ומשום", "תענוג"]
def paragraph15 : List String := ["לא", "בקטנים", "ומשום", "צער", "דיקא", "נמי", "דקתני"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev supportsBasket (broad young publicWay : Bool) := !publicWay && (broad || young)

theorem textualCase (b y : Bool) :
    ((words.drop 23).take 5 = ["ולא", "סייחים", "בטרסקלין", "שבפיהם", "לרה\"ר"] ∧
     (words.drop 70).take 7 = ["לרה\"ר", "הוא", "דלא", "הא", "בחצר", "שפיר", "דמי"]) ∧
    (supportsBasket b y true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases y <;> decide

theorem consequence (y : Bool) :
    ((words.drop 77).take 5 = ["מאי", "לאו", "בגדולים", "ומשום", "תענוג"] ∧
     (words.drop 82).take 4 = ["לא", "בקטנים", "ומשום", "צער"]) ∧
    (supportsBasket true y false ≠ supportsBasket false y false ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.FoalsAndTheCourtyardInference
