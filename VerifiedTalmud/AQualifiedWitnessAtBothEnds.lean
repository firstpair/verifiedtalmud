import VerifiedTalmud.Catalog
/-! 128a:11. Model the baraita offered against the suggested exceptions of Shmuel, Rav Sheshet and Rav Pappa. Rabbi Abba’s message to Rav Yosef bar Ḥama concerns loss of sight before testimony. For the listed temporary impediments only the observation and testimony endpoints matter. Assume all other qualifications hold. -/
namespace Talmud.AQualifiedWitnessAtBothEnds
open Catalog

def words : List String := ["זה", "הכלל", "כל", "שתחלתו", "או", "סופו", "בפסלות", "פסול", "תחלתו", "וסופו", "בכשרות", "כשר"]
def context128ap7 : List String := ["שלח", "ליה", "רבי", "אבא", "לרב", "יוסף", "בר", "חמא", "היה", "יודע", "לו", "בעדות", "קרקע", "עד", "שלא", "נסתמא", "ונסתמא", "פסול"]
def context128ap8 : List String := ["ושמואל", "אמר", "כשר", "אפשר", "דמכוין", "מצרנהא", "אבל", "גלימא", "לא", "ורב", "ששת", "אמר", "אפי'", "גלימא", "אפשר", "דמכוין", "מדת", "ארכו", "ומדת", "רחבו", "אבל", "נסכא", "לא", "ורב", "פפא", "אמר", "אפי'", "נסכא", "אפשר", "דמכוין", "מדת", "משקלותיו"]
def context128ap10 : List String := ["אבל", "היה", "יודע", "לו", "בעדות", "עד", "שלא", "נעשה", "חתנו", "ונעשה", "חתנו", "ומתה", "בתו", "פיקח", "ונתחרש", "וחזר", "ונתפקח", "פיתח", "ונסתמא", "וחזר", "ונתפתח", "שפוי", "ונשתטה", "וחזר", "ונשתפה", "כשר"]


def accepts (start _middle finish : Bool) := start && finish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((context128ap7.drop 2).take 2 = ["רבי", "אבא"]) else
  if p = «rav-yosef-b-chama» then decide ((context128ap7.drop 4).take 4 = ["לרב", "יוסף", "בר", "חמא"]) else
  if p = «shmuel-(amora)» then decide ((context128ap8.drop 0).take 2 = ["ושמואל", "אמר"]) else
  if p = «rav-sheshet» then decide ((context128ap8.drop 9).take 3 = ["ורב", "ששת", "אמר"]) else
  if p = «rav-pappa» then decide ((context128ap8.drop 23).take 3 = ["ורב", "פפא", "אמר"]) else
  false

theorem necessity (a b c : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 2).take 6 = ["כל", "שתחלתו", "או", "סופו", "בפסלות", "פסול"]) ∧
    ((accepts a b c = false ↔ a = false ∨ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem restoration (first last : Bool) :
    ((context128ap10.drop 17).take 4 = ["פיתח", "ונסתמא", "וחזר", "ונתפתח"] ∧
     (words.drop 8).take 4 = ["תחלתו", "וסופו", "בכשרות", "כשר"]) ∧
    (accepts first true last = accepts first false last ∧ accepts true false true = true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases last <;> decide

end Talmud.AQualifiedWitnessAtBothEnds
