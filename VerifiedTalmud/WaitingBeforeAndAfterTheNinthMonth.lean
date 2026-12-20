import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36a:6, 36a:10. Reish Lakish’s answer requires birth to release the co-wife through offspring. Treat viability as favorably as possible and isolate the remaining condition. Measure completed months. Waiting to marry alone allows the earlier ḥalitza disputed in the argument. Postponing both actions still leaves the separate publicity concern of Abaye bar Abba and Rav Ḥinnana bar Abaye. -/
namespace Talmud.WaitingBeforeAndAfterTheNinthMonth
open Catalog

def paragraph6 : List String := ["וא\"ת", "הלך", "אחר", "רוב", "נשים", "ורוב", "נשים", "ולד", "מעליא", "ילדן", "ולד", "אין", "פוטר", "עד", "שיצא", "לאויר", "העולם"]
def paragraph10 : List String := ["ולטעמיך", "תחלוץ", "ותנשא", "לאחר", "ט'"]
def context36ap5 : List String := ["אמר", "לך", "ר\"ל", "הכי", "קתני", "הכונס", "יבמתו", "ונמצאת", "מעוברת", "הרי", "זו", "לא", "תנשא", "צרתה", "שמא", "לא", "יהא", "הולד", "בן", "קיימא", "וחליצת", "מעוברת", "לא", "שמה", "חליצה", "וביאת", "מעוברת", "לא", "שמה", "ביאה"]
def context36ap7 : List String := ["א\"ר", "אלעזר", "אפשר", "איתא", "להא", "דריש", "לקיש", "ולא", "תנן", "לה", "במתניתין", "נפק", "דק", "ואשכח", "דתנן", "האשה", "שהלך", "בעלה", "וצרתה", "למדינת", "הים", "ובאו", "ואמרו", "לה", "מת", "בעלך", "הרי", "זו", "לא", "תנשא", "ולא", "תתייבם", "עד", "שתדע", "שמא", "מעוברת", "היא", "צרתה"]
def context36ap11 : List String := ["אלא", "בר", "מינה", "דההיא", "דאביי", "בר", "אבא", "ורב", "חיננא", "בר", "אביי", "דאמרי", "תרוייהו", "שמא", "יהא", "ולד", "בן", "קיימא", "ונמצא", "אתה", "מצריכה", "כרוז", "לכהונה"]
def context36ap9 : List String := ["אלא", "תחלוץ", "בתוך", "תשעה", "ותנשא", "לאחר", "תשעה"]
def words : List String := paragraph6 ++ paragraph10

def exonerates (born viable : Bool) := born && viable
def delayed (release marriage : Nat) := decide (9 ≤ release ∧ release ≤ marriage)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context36ap5.drop 0).take 3 = ["אמר", "לך", "ר\"ל"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context36ap7.drop 1).take 1 = ["אלעזר"]) else
  if p = «abaye-bar-abba» then decide ((context36ap11.drop 4).take 3 = ["דאביי", "בר", "אבא"]) else
  if p = «rav-hinnana-bar-abaye» then decide ((context36ap11.drop 7).take 4 = ["ורב", "חיננא", "בר", "אביי"]) else
  false

theorem majorityBeforeBirth (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 12 = ["ורוב", "נשים", "ולד", "מעליא", "ילדן", "ולד", "אין", "פוטר", "עד", "שיצא", "לאויר", "העולם"]) ∧
    (exonerates b true ≠ true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem bothActsLater (r m : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abaye-bar-abba» = true ∧
     inPassage «rav-hinnana-bar-abaye» = true ∧
     (context36ap9.drop 1).take 6 = ["תחלוץ", "בתוך", "תשעה", "ותנשא", "לאחר", "תשעה"] ∧
     (words.drop 18).take 4 = ["תחלוץ", "ותנשא", "לאחר", "ט'"]) ∧
    (r ≤ m → 9 ≤ m → (delayed r m = false ↔ r < 9)) := by
  refine ⟨by decide, ?_⟩
  simp [delayed] <;> omega

end Talmud.WaitingBeforeAndAfterTheNinthMonth
