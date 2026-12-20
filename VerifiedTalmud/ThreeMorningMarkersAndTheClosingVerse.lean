import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.SunriseAndTheThirdHour
/-! 9b:10, 9b:11, 9b:15, 9b:25. Retain ordinary Torah reading for a recitation outside the preferred interval. In the earlier inclusive window, among recitations after the opening, the late case is exactly the complement of timely performance. The discussion of the opening test alongside Rabbi Eliezer’s blue and green contrast rejects separate bundles already distinguishable at night. The finer test supplies a daylight distinction under the proposed observations. Model Abaye’s cited practice reported by Rabbi Yoḥanan. With no gap after the redemption blessing, reaching prayer precisely at sunrise fixes the latest start for a given duration. Rabbi Yehuda son of Rabbi Shimon ben Pazi relates the placement to David’s prior chapters. Treating the first two psalms as one reduces nineteen to eighteen. This supplies a placement argument beyond the two possible readings of the words themselves. -/
namespace Talmud.ThreeMorningMarkersAndTheClosingVerse
open Catalog

def paragraph10 : List String := ["הקורא", "מכאן", "ואילך", "לא", "הפסיד", "כאדם", "הקורא", "בתורה:"]
def paragraph11 : List String := ["גמ׳", "מאי", "בין", "תכלת", "ללבן", "אילימא", "בין", "גבבא", "דעמרא", "חיורא", "לגבבא", "דעמרא", "דתכלתא", "הא", "בליליא", "נמי", "מידע", "ידעי", "אלא", "בין", "תכלת", "שבה", "ללבן", "שבה."]
def paragraph15 : List String := ["א\"ר", "זירא", "מאי", "קראה", "(תהלים", "עב,", "ה)", "ייראוך", "עם", "שמש", "ולפני", "ירח", "דור", "דורים"]
def paragraph25 : List String := ["מכדי", "האי", "יהיו", "לרצון", "אמרי", "פי", "משמע", "לבסוף", "ומשמע", "מעיקרא", "דבעינא", "למימר", "מ\"ט", "תקנוהו", "רבנן", "לאחר", "י\"ח", "ברכות", "לימרו", "מעיקרא"]
def context9bp9 : List String := ["מתני׳", "מאימתי", "קורין", "את", "שמע", "בשחרית", "משיכיר", "בין", "תכלת", "ללבן", "ר'", "אליעזר", "אומר", "בין", "תכלת", "לכרתי", "(וגומרה)", "עד", "הנץ", "החמה", "ר'", "יהושע", "אומר", "עד", "שלש", "שעות", "שכן", "דרך", "מלכים", "לעמוד", "בשלש", "שעות"]
def context9bp13 : List String := ["אמר", "רב", "הונא", "הלכה", "כאחרים", "אמר", "אביי", "לתפילין", "כאחרים", "לק\"ש", "כותיקין", "דאמר", "ר'", "יוחנן", "ותיקין", "היו", "גומרין", "אותה", "עם", "הנץ", "החמה"]
def context9bp26 : List String := ["א\"ר", "יהודה", "בריה", "דר'", "שמעון", "בן", "פזי", "הואיל", "ולא", "אמרו", "דוד", "אלא", "לאחר", "י\"ח", "פרשיות", "לפיכך", "תקינו", "רבנן", "לאחר", "י\"ח", "ברכות."]
def context9bp14 : List String := ["תניא", "נמי", "הכי", "ותיקין", "היו", "גומרין", "אותה", "עם", "הנץ", "החמה", "כדי", "שיסמוך", "גאולה", "לתפלה", "ונמצא", "מתפלל", "ביום"]
def context9bp28 : List String := ["אשרי", "האיש", "ולמה", "רגשו", "גוים", "חדא", "פרשה", "היא"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph15 ++ paragraph25

def late (limit time : Nat) := limit < time
def testColor (sameStrand daylight : Bool) := !sameStrand || daylight
def chapterCount (n : Nat) := n - 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context9bp9.drop 21).take 2 = ["יהושע", "אומר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context9bp9.drop 11).take 2 = ["אליעזר", "אומר"]) else
  if p = «rav-zera» then decide ((words.drop 33).take 1 = ["זירא"]) else
  if p = «abaye» then decide ((context9bp13.drop 5).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context9bp13.drop 13).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» then decide ((context9bp26.drop 1).take 6 = ["יהודה", "בריה", "דר'", "שמעון", "בן", "פזי"]) else
  if p = «king-david» then decide ((context9bp26.drop 10).take 1 = ["דוד"]) else
  false

theorem later (opening t stop : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 8 = ["הקורא", "מכאן", "ואילך", "לא", "הפסיד", "כאדם", "הקורא", "בתורה:"]) ∧
    (opening ≤ t → (late stop t ↔ ¬ SunriseAndTheThirdHour.window opening stop t)) := by
  refine ⟨by decide, ?_⟩
  unfold late SunriseAndTheThirdHour.window
  omega

theorem colors (same : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 7 = ["בין", "גבבא", "דעמרא", "חיורא", "לגבבא", "דעמרא", "דתכלתא"] ∧
     (words.drop 26).take 6 = ["אלא", "בין", "תכלת", "שבה", "ללבן", "שבה."]) ∧
    (testColor same true ≠ testColor same false ↔ same = true) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

theorem sun (duration sun start : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context9bp14.drop 10).take 4 = ["כדי", "שיסמוך", "גאולה", "לתפלה"] ∧
     (words.drop 39).take 7 = ["ייראוך", "עם", "שמש", "ולפני", "ירח", "דור", "דורים"]) ∧
    (duration ≤ sun → (start + duration = sun ↔ start = sun - duration)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem eighteen (n : Nat) :
    (inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     inPassage «king-david» = true ∧
     (context9bp28.drop 5).take 3 = ["חדא", "פרשה", "היא"] ∧
     (words.drop 52).take 4 = ["משמע", "לבסוף", "ומשמע", "מעיקרא"] ∧
     (words.drop 58).take 6 = ["מ\"ט", "תקנוהו", "רבנן", "לאחר", "י\"ח", "ברכות"]) ∧
    (1 < n → (chapterCount n = 18 ↔ n = 19)) := by
  refine ⟨by decide, ?_⟩
  unfold chapterCount
  omega

end Talmud.ThreeMorningMarkersAndTheClosingVerse
