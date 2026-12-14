import VerifiedTalmud.Catalog
/-! 16b:8–9. The second flag marks continued practice, in the saying Rav Yehuda cites from Rav. The second flag marks that open rebuke would shame Rav’s son. -/
namespace Talmud.RebukeAndHumility
open Catalog

def paragraph8 : List String := ["בעא", "מיניה", "רבי", "יהודה", "בריה", "דר'", "שמעון", "תוכחה", "לשמה", "וענוה", "שלא", "לשמה", "הי", "מינייהו", "עדיפא", "אמר", "ליה", "ולא", "מודית", "דענוה", "לשמה", "עדיפא", "דאמר", "מר", "ענוה", "גדולה", "מכולם", "שלא", "לשמה", "נמי", "עדיפא", "דאמר", "רב", "יהודה", "אמר", "רב", "לעולם", "יעסוק", "אדם", "בתורה", "ובמצות", "אע\"פ", "שלא", "לשמה", "שמתוך", "שלא", "לשמה", "בא", "לשמה"]
def paragraph9 : List String := ["היכי", "דמי", "תוכחה", "לשמה", "וענוה", "שלא", "לשמה", "כי", "הא", "דרב", "הונא", "וחייא", "בר", "רב", "הוו", "יתבי", "קמיה", "דשמואל", "אמר", "ליה", "חייא", "בר", "רב", "חזי", "מר", "דקא", "מצער", "לי", "קביל", "עליה", "דתו", "לא", "מצער", "ליה", "בתר", "דנפיק", "אמר", "ליה", "הכי", "והכי", "קא", "עביד", "אמר", "ליה", "אמאי", "לא", "אמרת", "ליה", "באנפיה", "אמר", "ליה", "חס", "לי", "דליכסוף", "זרעיה", "דרב", "על", "ידאי"]

def words : List String := paragraph8 ++ paragraph9
abbrev reachesSincerity (startsSincere persists : Bool) := startsSincere || persists
abbrev rebukedOpenly (present wouldShame : Bool) := present && !wouldShame

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehuda-b-rabbi-shimon» then decide ((words.drop 2).take 3 = ["רבי", "יהודה", "בריה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 32).take 4 = ["רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 34).take 3 = ["אמר", "רב", "לעולם"]) else
  if p = «rav-huna» then decide ((words.drop 58).take 2 = ["דרב", "הונא"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 60).take 3 = ["וחייא", "בר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 66).take 1 = ["דשמואל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehuda-b-rabbi-shimon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 44).take 5 = ["שמתוך", "שלא", "לשמה", "בא", "לשמה"]) ∧
    (reachesSincerity false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehuda-b-rabbi-shimon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 93).take 5 = ["אמאי", "לא", "אמרת", "ליה", "באנפיה"]) ∧
    (rebukedOpenly true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RebukeAndHumility
