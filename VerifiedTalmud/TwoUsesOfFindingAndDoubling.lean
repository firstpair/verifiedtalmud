import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 64b:3, 64b:12, 64b:17, 64b:20, 64b:21. The closing word living restricts that reading. The additional general words provide the broader route discussed by Ravina. Compare only this restriction, holding the other qualifications fixed. Rava bar Ahilai explains Rav’s exemption when admission precedes the witnesses. The alternative reading uses condemnation by the judges to exclude self-condemnation. Compare fines alone. For Rabbi Ya’akov’s actual thief compare a mandatory oath with the independent doubling rule. Assume proof and no admission. Abaye explains that the inference from wrongful possession already supplies the sworn case. Only the actual thief without an oath gains coverage from the independent clause. Count the roof, courtyard and enclosure as the thief’s domain. The baraita needs an extension exactly for possession there without physical holding. The reply points to the two different verb forms. -/
namespace Talmud.TwoUsesOfFindingAndDoubling
open Catalog

def paragraph3 : List String := ["כלל", "ופרט", "וכלל", "מאי", "קא", "מהני", "ליה", "אי", "לאתויי", "כל", "דבר", "הא", "חיים", "כתיב", "בעלי", "חיים", "אין", "מידי", "אחרינא", "לא", "משום", "הכא", "איצטריך", "אם", "המצא"]
def paragraph12 : List String := ["ולמ\"ד", "תרוייהו", "בטוען", "טענת", "גנב", "דהאי", "אם", "המצא", "תמצא", "מפיק", "ליה", "לגנב", "עצמו", "מרשיע", "עצמו", "מנלן", "(שמות", "כב,", "ח)", "מאשר", "ירשיעון", "אלהים", "ולא", "המרשיע", "את", "עצמו"]
def paragraph17 : List String := ["ואימא", "גנב", "עצמו", "בשבועה"]
def paragraph20 : List String := ["אלא", "שנים", "ישלם", "דכתב", "רחמנא", "בגנב", "עצמו", "למה", "לי", "דאפילו", "שלא", "בשבועה"]
def paragraph21 : List String := ["והאי", "אם", "המצא", "להכי", "הוא", "דאתא", "הא", "מיבעי", "ליה", "לכדתניא", "ידו"]
def context64bp4 : List String := ["אמרי", "והא", "שני", "כללות", "דסמיכי", "אהדדי", "נינהו", "אמר", "רבינא", "כדאמרי", "במערבא", "כל", "מקום", "שאתה", "מוצא", "שני", "כללות", "הסמוכים", "זה", "לזה", "הטל", "פרט", "ביניהם", "ודונם", "בכלל", "ופרט"]
def context64bp11 : List String := ["מבעי", "לי'", "לכדרבא", "בר", "אהילאי", "דאמר", "רבא", "בר", "אהילאי", "מאי", "טעמא", "דרב", "דאמר", "מודה", "בקנס", "ואחר", "כך", "באו", "עדים", "פטור", "דכתיב", "אם", "המצא", "תמצא", "אם", "המצא", "בעדים", "תמצא", "בדיינים", "פרט", "למרשיע", "את", "עצמו"]
def context64bp18 : List String := ["לא", "ס\"ד", "דתניא", "רבי", "יעקב", "אומר", "שנים", "ישלם", "שלא", "בשבועה", "אתה", "אומר", "שלא", "בשבועה", "או", "אינו", "אלא", "בשבועה", "אמרת", "לא", "כך", "היה"]
def context64bp19 : List String := ["מאי", "לא", "כך", "היה", "אמר", "אביי", "לא", "לכתוב", "רחמנא", "שנים", "ישלם", "בגנב", "וליתי", "בק\"ו", "מטוען", "טענת", "גנב", "ומה", "טוען", "טענת", "גנב", "דבהיתירא", "אתא", "לידיה", "אמר", "קרא", "לישלם", "תרי", "גנב", "עצמו", "דבאיסורא", "אתא", "לידיה", "לא", "כל", "שכן"]
def context65ap1 : List String := ["אין", "לי", "אלא", "ידו", "גגו", "חצירו", "וקרפיפו", "מנין", "ת\"ל", "(שמות", "כב,", "ג)", "אם", "המצא", "תמצא", "מ\"מ"]
def context65ap2 : List String := ["א\"כ", "לימא", "קרא", "או", "המצא", "המצא", "או", "תמצא", "תמצא", "מדשני", "קרא", "ש\"מ", "תרתי:"]
def words : List String := paragraph3 ++ paragraph12 ++ paragraph17 ++ paragraph20 ++ paragraph21

def included (furtherGeneralization animal : Bool) := furtherGeneralization || animal
def fine (priorAdmission courtProof : Bool) := courtProof && !priorAdmission
def double (actualThief oath : Bool) := actualThief || oath
def possessed (hand domain : Bool) := hand || domain

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context64bp4.drop 7).take 2 = ["אמר", "רבינא"]) else
  if p = «rav» then decide ((context64bp11.drop 10).take 2 = ["טעמא", "דרב"]) else
  if p = «rava-b-ahilai» then decide ((context64bp11.drop 5).take 4 = ["דאמר", "רבא", "בר", "אהילאי"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((context64bp18.drop 3).take 3 = ["רבי", "יעקב", "אומר"]) else
  if p = «abaye» then decide ((context64bp19.drop 4).take 2 = ["אמר", "אביי"]) else
  false

theorem living (animal : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 14).take 11 = ["בעלי", "חיים", "אין", "מידי", "אחרינא", "לא", "משום", "הכא", "איצטריך", "אם", "המצא"]) ∧
    (included true animal ≠ included false animal ↔ animal = false) := by
  refine ⟨by decide, ?_⟩
  cases animal <;> decide

theorem admission (witnesses : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rava-b-ahilai» = true ∧
     (words.drop 38).take 3 = ["מרשיע", "עצמו", "מנלן"] ∧
     (words.drop 44).take 7 = ["מאשר", "ירשיעון", "אלהים", "ולא", "המרשיע", "את", "עצמו"]) ∧
    (fine true witnesses = false ∧ (fine false witnesses ≠ fine true witnesses ↔ witnesses = true)) := by
  refine ⟨by decide, ?_⟩
  cases witnesses <;> decide

theorem question (oath : Bool) :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 51).take 4 = ["ואימא", "גנב", "עצמו", "בשבועה"]) ∧
    (double true oath ≠ double false oath ↔ oath = false) := by
  refine ⟨by decide, ?_⟩
  cases oath <;> decide

theorem excess (actual sworn : Bool) :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 55).take 12 = ["אלא", "שנים", "ישלם", "דכתב", "רחמנא", "בגנב", "עצמו", "למה", "לי", "דאפילו", "שלא", "בשבועה"]) ∧
    ((double actual sworn = true ∧ sworn = false) ↔ actual = true ∧ sworn = false) := by
  refine ⟨by decide, ?_⟩
  cases actual <;> cases sworn <;> decide

theorem domain (hand domain : Bool) :
    ((context65ap1.drop 4).take 4 = ["גגו", "חצירו", "וקרפיפו", "מנין"] ∧
     (context65ap2.drop 9).take 4 = ["מדשני", "קרא", "ש\"מ", "תרתי:"] ∧
     (words.drop 67).take 11 = ["והאי", "אם", "המצא", "להכי", "הוא", "דאתא", "הא", "מיבעי", "ליה", "לכדתניא", "ידו"]) ∧
    ((possessed hand domain = true ∧ hand = false) ↔ hand = false ∧ domain = true) := by
  refine ⟨by decide, ?_⟩
  cases hand <;> cases domain <;> decide

end Talmud.TwoUsesOfFindingAndDoubling
