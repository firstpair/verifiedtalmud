import VerifiedTalmud.Catalog
/-! 23a:2–3. In the days of Shimon ben Shetaḥ rain fell only on Tuesday nights and Friday nights, when people were not about. The flags mark those two nights. In the days of Herod rain fell at night, and by day the wind scattered the clouds and the people went to work. The flag marks night. -/
namespace Talmud.RainOnlyByNightUnderShimonAndHerod
open Catalog

def paragraph2 : List String := ["שכן", "מצינו", "בימי", "שמעון", "בן", "שטח", "שירדו", "להם", "גשמים", "בלילי", "רביעיות", "ובלילי", "שבתות", "עד", "שנעשו", "חטים", "ככליות", "ושעורים", "כגרעיני", "זיתים", "ועדשים", "כדינרי", "זהב", "וצררו", "מהם", "דוגמא", "לדורות", "להודיע", "כמה", "החטא", "גורם", "שנאמר", "(ירמיהו", "ה,", "כה)", "עונותיכם", "הטו", "אלה", "וחטאתיכם", "מנעו", "הטוב", "מכם"]
def paragraph3 : List String := ["וכן", "מצינו", "בימי", "הורדוס", "שהיו", "עוסקין", "בבנין", "בהמ\"ק", "והיו", "יורדין", "גשמים", "בלילה", "למחר", "נשבה", "הרוח", "ונתפזרו", "העבים", "וזרחה", "החמה", "ויצאו", "העם", "למלאכתן", "וידעו", "שמלאכת", "שמים", "בידיהם:"]

def words : List String := paragraph2 ++ paragraph3
abbrev rainyNight (p : Person) (wedEve shabbatEve : Bool) : Bool := decide (p = «shimon-b-shetach») && (wedEve || shabbatEve)
abbrev workday (p : Person) (night : Bool) : Bool := decide (p = «herod») && !night

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-shetach» then decide ((words.drop 3).take 3 = ["שמעון", "בן", "שטח"]) else
  if p = «herod» then decide ((words.drop 45).take 1 = ["הורדוס"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «shimon-b-shetach» = true ∧
     inPassage «herod» = true ∧
     (words.drop 2).take 11 = ["בימי", "שמעון", "בן", "שטח", "שירדו", "להם", "גשמים", "בלילי", "רביעיות", "ובלילי", "שבתות"]) ∧
    (rainyNight «shimon-b-shetach» w s = (w || s)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (n : Bool) :
    (inPassage «shimon-b-shetach» = true ∧
     inPassage «herod» = true ∧
     (words.drop 42).take 7 = ["וכן", "מצינו", "בימי", "הורדוס", "שהיו", "עוסקין", "בבנין"]) ∧
    (workday «herod» n = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.RainOnlyByNightUnderShimonAndHerod
