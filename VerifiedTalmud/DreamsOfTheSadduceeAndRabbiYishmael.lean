import VerifiedTalmud.Catalog
/-! 56b:4–6. The flags mark that the Sadducee dreamed of watering olives with oil and that Rabbi Yishmael read it as a sin. He read it as relations with his mother. Rabbi Yishmael reads kappa as beam and deka as ten: the tenth beam (one beam counted to ten). -/
namespace Talmud.DreamsOfTheSadduceeAndRabbiYishmael
open Catalog

def paragraph4 : List String := ["אמר", "ליה", "ההוא", "צדוקי", "לר'", "ישמעאל", "ראיתי", "שאני", "משקה", "שמן", "לזיתים", "אמר", "ליה", "בא", "על", "אמו", "אמר", "ליה", "חזאי", "דקטיף", "לי", "כוכבא", "אמר", "ליה", "בר", "ישראל", "גנבת", "אמר", "ליה", "חזאי", "דבלעתי", "לכוכבא", "אמר", "ליה", "בר", "ישראל", "זבנתיה", "ואכלת", "לדמיה", "אמר", "ליה", "חזאי", "עיני", "דנשקן", "אהדדי", "אמר", "ליה", "בא", "על", "אחותו", "אמר", "ליה", "חזאי", "דנשקי", "סיהרא", "אמר", "ליה", "בא", "על", "אשת", "ישראל", "אמר", "ליה", "חזאי", "דדריכנא", "בטונא", "דאסא", "אמר", "ליה", "בא", "על", "נערה", "המאורסה", "אמר", "ליה", "חזאי", "טונא", "מעילאי", "והוא", "מתתאי", "אמר", "ליה", "משכבך", "הפוך", "אמר", "ליה", "חזאי", "עורבי", "דהדרי", "לפורייה", "אמר", "ליה", "אשתך", "זנתה", "מאנשים", "הרבה", "אמר", "ליה", "חזאי", "יוני", "דהדרי", "לפורייה", "אמר", "ליה", "נשים", "הרבה", "טמאת", "אמר", "ליה", "חזאי", "דנקיט", "תרי", "יוני", "ופרחן", "אמר", "ליה", "תרתי", "נשי", "נסבת", "ופטרתינון", "בלא", "גט"]
def paragraph5 : List String := ["אמר", "ליה", "חזאי", "דקליפנא", "ביעי", "אמר", "ליה", "שכבי", "קא", "משלחת", "אמר", "ליה", "כולהו", "איתנהו", "בי", "בר", "מהא", "דליתיה", "אדהכי", "והכי", "אתיא", "האי", "איתתא", "ואמרה", "ליה", "האי", "גלימא", "דמכסא", "דגברא", "פלוני", "הוא", "דמית", "ואשלחתיה"]
def paragraph6 : List String := ["אמר", "ליה", "חזאי", "דאמרי", "לי", "שבק", "לך", "אבוך", "נכסי", "בקפודקיא", "אמר", "ליה", "אית", "לך", "נכסי", "בקפודקיא", "אמר", "ליה", "לאו", "אזל", "אבוך", "לקפודקיא", "אמר", "ליה", "לאו", "אם", "כן", "קפא", "כשורא", "דיקא", "עשרה", "זיל", "חזי", "קפא", "דריש", "עשרה", "שהיא", "מלאה", "זוזי", "אזל", "אשכח", "שהיא", "מלאה", "זוזי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev sinIndicated (oilOnOlives guiltyReading : Bool) : Bool := oilOnOlives && guiltyReading
abbrev kappaDeka (beam ten : Nat) : Nat := beam * ten

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 4).take 2 = ["לר'", "ישמעאל"]) else
  false

theorem textualCase (o g : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 3 = ["בא", "על", "אמו"]) ∧
    (sinIndicated o g = true ↔ o = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases g <;> decide

theorem consequence (b : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 182).take 4 = ["קפא", "כשורא", "דיקא", "עשרה"]) ∧
    (b = 1 → kappaDeka b 10 = 10) := by
  refine ⟨by decide, ?_⟩
  unfold kappaDeka
  omega

end Talmud.DreamsOfTheSadduceeAndRabbiYishmael
