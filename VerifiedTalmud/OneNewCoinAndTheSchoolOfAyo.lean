import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 37b:7, 37b:8, 37b:10. Take Rabbi Yosei’s concession to presuppose at least one new coin. Uniqueness then holds exactly when a second eligible coin is unavailable, regardless of the old coins. Allow the first clause to supply the wording to the second. With a unique new coin, only this branch of the proposed explanation accounts for the phrase. Rav Naḥman gives no answer. The school of Ayo is suggested and set aside. Rav Yosef cites a dispute. Compare only the results for a choice before dark and a later one without attributing the suggested answer to Rav Naḥman. -/
namespace Talmud.OneNewCoinAndTheSchoolOfAyo
open Catalog

def paragraph7 : List String := ["האי", "סלע", "חדשה", "ה\"ד", "אי", "דאיכא", "תרתי", "תלת", "דיש", "ברירה", "היינו", "קמייתא", "אלא", "דליכא", "אלא", "חדא", "מאי", "תעלה"]
def paragraph8 : List String := ["איידי", "דתני", "רישא", "תעלה", "תנא", "סיפא", "נמי", "תעלה"]
def paragraph10 : List String := ["אישתיק", "ולא", "א\"ל", "ולא", "מידי", "ולימא", "ליה", "תנא", "דבי", "איו", "הוא", "לא", "שמיע", "ליה"]
def context37bp6 : List String := ["הא", "ודאי", "איפכא", "תניא", "דקתני", "סיפא", "ומודה", "רבי", "יוסי", "באומר", "מעשר", "שיש", "לי", "בתוך", "ביתי", "יהא", "מחולל", "על", "סלע", "חדשה", "שתעלה", "בידי", "מן", "הכיס", "שחילל", "מדקאמר", "הכא", "שחילל", "מכלל", "דהתם", "לא", "חילל"]
def context37bp9 : List String := ["א\"ל", "רבא", "לרב", "נחמן", "מאן", "האי", "תנא", "דאפילו", "בדרבנן", "לית", "ליה", "ברירה", "דתניא", "אמר", "לחמשה", "הריני", "מערב", "על", "איזה", "מכם", "שארצה", "רציתי", "ילך", "לא", "רציתי", "לא", "ילך", "רצה", "מבעו\"י", "עירובו", "עירוב", "משחשיכה", "אין", "עירובו", "עירוב"]
def context37bp11 : List String := ["רב", "יוסף", "אמר", "תנאי", "שקלת", "מעלמא", "תנאי", "היא", "דתניא", "הריני", "מערב", "לשבתות", "של", "כל", "השנה", "רציתי", "אלך", "לא", "רציתי", "לא", "אלך", "רצה", "מבעוד", "יום", "עירובו", "עירוב", "משחשיכה", "רבי", "שמעון", "אומר", "עירובו", "עירוב", "וחכמים", "אומרים", "אין", "עירובו", "עירוב"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph10

def uniqueChoice (eligible : Nat) := eligible = 1
def formula (copied : Bool) (n : Nat) := copied = true ∨ 1 < n
def later (allows choiceBefore : Bool) := choiceBefore || allows

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context37bp6.drop 6).take 3 = ["ומודה", "רבי", "יוסי"]) else
  if p = «ayo-eruv» then decide ((words.drop 33).take 3 = ["תנא", "דבי", "איו"]) else
  if p = «rava» then decide ((context37bp9.drop 1).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context37bp9.drop 2).take 2 = ["לרב", "נחמן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context37bp11.drop 0).take 2 = ["רב", "יוסף"]) else
  false

theorem oneNew (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 8 = ["אי", "דאיכא", "תרתי", "תלת", "דיש", "ברירה", "היינו", "קמייתא"] ∧
     (words.drop 12).take 4 = ["אלא", "דליכא", "אלא", "חדא"]) ∧
    (0 < n → (uniqueChoice n ↔ ¬2 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  unfold uniqueChoice
  omega

theorem parallelPhrase (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 8 = ["איידי", "דתני", "רישא", "תעלה", "תנא", "סיפא", "נמי", "תעלה"]) ∧
    (uniqueChoice n → formula true n ∧ ¬formula false n) := by
  refine ⟨by decide, ?_⟩
  simp [uniqueChoice, formula] <;> omega

theorem silence (beforeDark : Bool) :
    (inPassage «ayo-eruv» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (context37bp9.drop 27).take 8 = ["רצה", "מבעו\"י", "עירובו", "עירוב", "משחשיכה", "אין", "עירובו", "עירוב"] ∧
     (words.drop 26).take 5 = ["אישתיק", "ולא", "א\"ל", "ולא", "מידי"] ∧
     (words.drop 33).take 7 = ["תנא", "דבי", "איו", "הוא", "לא", "שמיע", "ליה"]) ∧
    (later false beforeDark ≠ later true beforeDark ↔ beforeDark = false) := by
  refine ⟨by decide, ?_⟩
  cases beforeDark <;> decide

end Talmud.OneNewCoinAndTheSchoolOfAyo
