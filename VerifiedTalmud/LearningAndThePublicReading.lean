import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.LeavingBetweenReadersOrVerses
/-! 8a:16, 8a:21, 8a:25, 8a:29. Rafram’s reply in Rav Ḥisda’s name distinguishes gates marked by halakhic study. For this reported preference, being a gathering place alone cannot supply the extra qualification. Rabbi Ḥiyya bar Ami reports Ulla’s comparison. Encode the two phrases as praise for this world and for the world to come. Compare the words present in these two verses, without inferring that the pious lack a future reward. Rav Huna bar Yehuda reports Rabbi Menaḥem in Rabbi Ami’s name. Compare Rabbi Abbahu’s departure between readers with Rav Pappa’s unanswered question about verses. In the earlier model only the reader interval certifies a settled permission here. Separate Rav Sheshet’s change of orientation from an exit. His explanation distinguishes two study activities. The described turn does not by itself supply departure during a reading. -/
namespace Talmud.LearningAndThePublicReading
open Catalog

def paragraph16 : List String := ["אמר", "ליה", "רבא", "לרפרם", "בר", "פפא", "לימא", "לן", "מר", "מהני", "מילי", "מעלייתא", "דאמרת", "משמיה", "דרב", "חסדא", "במילי", "דבי", "כנישתא"]
def paragraph21 : List String := ["ואמר", "רבי", "חייא", "בר", "אמי", "משמיה", "דעולא", "גדול", "הנהנה", "מיגיעו", "יותר", "מירא", "שמים", "דאילו", "גבי", "ירא", "שמים", "כתיב", "(תהלים", "קיב,", "א)", "אשרי", "איש", "ירא", "את", "ה'", "ואילו", "גבי", "נהנה", "מיגיעו", "כתיב", "(תהלים", "קכח,", "ב)", "יגיע", "כפיך", "כי", "תאכל", "אשריך", "וטוב", "לך", "אשריך", "בעולם", "הזה", "וטוב", "לך", "לעולם", "הבא", "ולגבי", "ירא", "שמים", "וטוב", "לך", "לא", "כתיב", "ביה:"]
def paragraph25 : List String := ["אמר", "רב", "הונא", "בר", "יהודה", "אמר", "רבי", "מנחם", "אמר", "ר'", "אמי", "מאי", "דכתי'", "(ישעיהו", "א,", "כח)", "ועוזבי", "ה'", "יכלו", "זה", "המניח", "ס\"ת", "ויוצא"]
def paragraph29 : List String := ["רב", "ששת", "מהדר", "אפיה", "וגריס", "אמר", "אנן", "בדידן", "ואינהו", "בדידהו:"]
def context8ap26 : List String := ["רבי", "אבהו", "נפיק", "בין", "גברא", "לגברא."]
def context8ap27 : List String := ["בעי", "רב", "פפא", "בין", "פסוקא", "לפסוקא", "מהו"]
def context8ap17 : List String := ["אמר", "ליה", "הכי", "אמר", "רב", "חסדא", "מאי", "דכתי'", "(תהלים", "פז,", "ב)", "אוהב", "ה'", "שערי", "ציון", "מכל", "משכנות", "יעקב", "אוהב", "ה'", "שערים", "המצויינים", "בהלכה", "יותר", "מבתי", "כנסיות", "ומבתי", "מדרשות"]
def context8ap28 : List String := ["תיקו"]
def words : List String := paragraph16 ++ paragraph21 ++ paragraph25 ++ paragraph29

def preferred (studyOfLaw _assembly : Bool) := studyOfLaw
def praised (enjoysLabor : Bool) := (true, enjoysLabor)
def departure (exits duringReading : Bool) := exits && duringReading

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "ליה", "רבא"]) else
  if p = «rafram-(i)» then decide ((words.drop 3).take 3 = ["לרפרם", "בר", "פפא"]) else
  if p = «rav-chisda» then decide ((words.drop 14).take 2 = ["דרב", "חסדא"]) else
  if p = «rav-hiyya-b-ami» then decide ((words.drop 20).take 4 = ["רבי", "חייא", "בר", "אמי"]) else
  if p = «ulla» then decide ((words.drop 25).take 1 = ["דעולא"]) else
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 76).take 4 = ["רב", "הונא", "בר", "יהודה"]) else
  if p = «rabbi-menahem» then decide ((words.drop 81).take 2 = ["רבי", "מנחם"]) else
  if p = «rabbi-ammi» then decide ((words.drop 85).take 1 = ["אמי"]) else
  if p = «rav-sheshet» then decide ((words.drop 98).take 2 = ["רב", "ששת"]) else
  if p = «rabbi-abahu» then decide ((context8ap26.drop 0).take 2 = ["רבי", "אבהו"]) else
  if p = «rav-pappa» then decide ((context8ap27.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem gates (gathering law : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rafram-(i)» = true ∧
     inPassage «rav-chisda» = true ∧
     (context8ap17.drop 20).take 3 = ["שערים", "המצויינים", "בהלכה"] ∧
     (words.drop 6).take 6 = ["לימא", "לן", "מר", "מהני", "מילי", "מעלייתא"] ∧
     (words.drop 16).take 3 = ["במילי", "דבי", "כנישתא"]) ∧
    (preferred true gathering ≠ preferred false gathering ∧ preferred law true = preferred law false) := by
  refine ⟨by decide, ?_⟩
  cases gathering <;> cases law <;> decide

theorem twoPhrases (labor : Bool) :
    (inPassage «rav-hiyya-b-ami» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 60).take 7 = ["אשריך", "בעולם", "הזה", "וטוב", "לך", "לעולם", "הבא"] ∧
     (words.drop 67).take 8 = ["ולגבי", "ירא", "שמים", "וטוב", "לך", "לא", "כתיב", "ביה:"]) ∧
    ((praised labor).1 = true ∧ ((praised labor).2 = true ↔ labor = true)) := by
  refine ⟨by decide, ?_⟩
  cases labor <;> decide

theorem pause (between during : Bool) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rabbi-menahem» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rav-pappa» = true ∧
     (context8ap28.drop 0).take 1 = ["תיקו"] ∧
     (words.drop 94).take 4 = ["זה", "המניח", "ס\"ת", "ויוצא"]) ∧
    ((LeavingBetweenReadersOrVerses.settled between && LeavingBetweenReadersOrVerses.mayLeave between during) = between) := by
  refine ⟨by decide, ?_⟩
  cases between <;> cases during <;> decide

theorem turning (active : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 100).take 3 = ["מהדר", "אפיה", "וגריס"] ∧
     (words.drop 104).take 4 = ["אנן", "בדידן", "ואינהו", "בדידהו:"]) ∧
    (departure false active = false ∧ (departure true active ≠ departure false active ↔ active = true)) := by
  refine ⟨by decide, ?_⟩
  cases active <;> decide

end Talmud.LearningAndThePublicReading
