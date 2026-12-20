import VerifiedTalmud.Catalog
/-! 89b:1, 89b:3, 89b:6–8. Rav Ashi answers the objection put to Ravina by Rav Reḥumi. Compare an implement requiring intact measure with suitable powder for covering. Legal disintegration defeats only the first criterion. Apply the opening view to the stated animals. Location, Temple period and side are independent of the requisite structure. The adjacent dispute about fetal status with Rabbi Yehuda is kept separate. The no-flavor proposal and the objection about transferred taste lead to a different account of simultaneous onset. Compare the outcomes with and without an additional sacred restriction while retaining the original one. -/
namespace Talmud.MeasureAndTheProhibitedSinew
open Catalog

def paragraph1 : List String := ["שיעורא", "בעינן", "ועבודת", "כוכבים", "כתותי", "מכתת", "שיעורא", "הכא", "כל", "מה", "דמכתת", "מעלי", "לכסוי:"]
def paragraph3 : List String := ["מתני׳", "גיד", "הנשה", "נוהג", "בארץ", "ובחוצה", "לארץ", "בפני", "הבית", "ושלא", "בפני", "הבית", "בחולין", "ובמוקדשין", "ונוהג", "בבהמה", "ובחיה", "בירך", "של", "ימין", "ובירך", "של", "שמאל", "ואינו", "נוהג", "בעוף", "מפני", "שאין", "לו", "כף"]
def paragraph6 : List String := ["גמ׳", "מוקדשין", "פשיטא", "משום", "דאקדשיה", "פקע", "ליה", "איסור", "גיד", "מיניה"]
def paragraph7 : List String := ["וכי", "תימא", "יש", "בגידין", "בנותן", "טעם", "ואתי", "איסור", "מוקדשין", "וחייל", "אאיסור", "גיד", "האי", "מוקדשין", "נוהג", "בגיד", "מיבעי", "ליה", "אלא", "קסבר", "אין", "בגידין", "בנותן", "טעם", "ובמוקדשין", "איסור", "גיד", "איכא", "איסור", "מוקדשין", "ליכא"]
def paragraph8 : List String := ["וסבר", "תנא", "דידן", "אין", "בגידין", "בנותן", "טעם", "והתנן", "ירך", "שנתבשל", "בה", "גיד", "הנשה", "אם", "יש", "בה", "בנותן", "טעם", "הרי", "זו", "אסורה"]
def context89ap16 : List String := ["אמר", "רב", "אשי", "הכי", "השתא", "התם"]
def context89ap14 : List String := ["יתיב", "רבינא", "וקאמר", "לה", "להא", "שמעתא", "איתיביה", "רב", "רחומי", "לרבינא", "שופר", "של", "עבודת", "כוכבים", "לא", "יתקע", "בו", "מאי", "לאו", "אם", "תקע", "לא", "יצא", "לא", "אם", "תקע", "יצא"]
def context89bp4 : List String := ["ונוהג", "בשליל", "ר'", "יהודה", "אומר", "אינו", "נוהג", "בשליל", "וחלבו", "מותר"]
def context89bp9 : List String := ["אלא", "הכא", "בולדות", "קדשים", "עסקינן", "וקסבר", "נוהג", "בשליל", "וקסבר", "ולדות", "קדשים", "במעי", "אמן", "הן", "קדושים", "דאיסור", "גיד", "ואיסור", "מוקדשין", "בהדי", "הדדי", "קאתי"]
def words : List String := paragraph1 ++ paragraph3 ++ paragraph6 ++ paragraph7 ++ paragraph8

def qualifies (measure disintegrated : Bool) := !(measure && disintegrated)
def sinew (joint bird _land _temple _right : Bool) := joint && !bird
def both (sinewBan otherBan : Bool) := (sinewBan, sinewBan && otherBan)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context89ap16.drop 1).take 2 = ["רב", "אשי"]) else
  if p = «rav-rechumi» then decide ((context89ap14.drop 7).take 2 = ["רב", "רחומי"]) else
  if p = «ravina-(i)» then decide ((context89ap14.drop 1).take 1 = ["רבינא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context89bp4.drop 3).take 1 = ["יהודה"]) else
  false

theorem powder (dust : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-rechumi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 2 = ["שיעורא", "בעינן"] ∧
     (words.drop 7).take 6 = ["הכא", "כל", "מה", "דמכתת", "מעלי", "לכסוי:"]) ∧
    (qualifies true dust ≠ qualifies false dust ↔ dust = true) := by
  refine ⟨by decide, ?_⟩
  cases dust <;> decide

theorem scope (land era right : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 3 = ["בארץ", "ובחוצה", "לארץ"] ∧
     (words.drop 30).take 6 = ["בירך", "של", "ימין", "ובירך", "של", "שמאל"] ∧
     (words.drop 36).take 7 = ["ואינו", "נוהג", "בעוף", "מפני", "שאין", "לו", "כף"]) ∧
    (sinew true false land era right = sinew true false (!land) (!era) (!right) ∧ sinew true false land era right = true ∧ sinew false true land era right = false) := by
  refine ⟨by decide, ?_⟩
  cases land <;> cases era <;> cases right <;> decide

theorem coexistence (extra : Bool) :
    ((context89bp9.drop 15).take 7 = ["דאיסור", "גיד", "ואיסור", "מוקדשין", "בהדי", "הדדי", "קאתי"] ∧
     (words.drop 46).take 7 = ["משום", "דאקדשיה", "פקע", "ליה", "איסור", "גיד", "מיניה"] ∧
     (words.drop 78).take 6 = ["איסור", "גיד", "איכא", "איסור", "מוקדשין", "ליכא"] ∧
     (words.drop 97).take 8 = ["אם", "יש", "בה", "בנותן", "טעם", "הרי", "זו", "אסורה"]) ∧
    ((both true extra).1 = true ∧ ((both true extra).2 = true ↔ extra = true) ∧ both true false ≠ both true true) := by
  refine ⟨by decide, ?_⟩
  cases extra <;> decide

end Talmud.MeasureAndTheProhibitedSinew
