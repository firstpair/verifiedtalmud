import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 6a:3–5, 6a:10–13, 6a:14–16. An intermediate point within four cubits is exempt relative to one carrier. Rav Pappa invokes Rabbi Eliezer’s view and Rav Aḥa restricts it. The analogy needs an exempt roadside for others as well. Code permission, rabbinic prohibition, inadvertent liability and deliberate liability in ascending order. Set the joining flag only for eligible yards or alleys. The ordinary karmelit stays at the second level. Distinguish the first threshold example from the alternative account modeled here. Under the latter the two door states agree precisely at the dimensions for a domain in its own right. This test does not apply to Rabbi Yehuda’s separate dispute about posts. -/
namespace Talmud.TheIntermediatePlaceAndTheThreshold
open Catalog

set_option maxRecDepth 4096

def paragraph3 : List String := ["אלא", "מידי", "דהוה", "אמעביר", "חפץ", "מתחלת", "ד'", "לסוף", "ד'", "התם", "לאו", "אע\"ג", "דאי", "מנח", "ליה", "בתוך", "ד'", "אמות", "פטור", "כי", "מנח", "ליה", "בסוף", "ד'", "אמות", "חייב", "ה\"נ", "ל\"ש"]
def paragraph4 : List String := ["מי", "דמי", "התם.", "לגבי", "דהאי", "גברא", "מקום", "פטור", "הוא", "לכ\"ע", "מקום", "חיוב", "הוא", "הכא", "לכ\"ע", "מקום", "פטור", "הוא"]
def paragraph5 : List String := ["אלא", "מידי", "דהוה", "אמוציא", "מרה\"י", "לרה\"ר", "דרך", "צדי", "רה\"ר", "התם", "לאו", "אע\"ג", "דאי", "מנח", "ליה", "אצדי", "רה\"ר", "פטור", "וכי", "מנח", "ליה", "ברה\"ר", "חייב", "ה\"נ", "ל\"ש"]
def paragraph10 : List String := ["ואיזו", "היא", "רה\"י", "חריץ", "שהוא", "עמוק", "י'", "ורחב", "ד'", "וכן", "גדר", "שהוא", "גבוה", "י'", "ורחב", "ד'", "זו", "היא", "רה\"י", "גמורה"]
def paragraph11 : List String := ["ואיזו", "היא", "רה\"ר", "סרטיא", "ופלטיא", "גדולה", "ומבואות", "המפולשין", "זו", "היא", "רה\"ר", "גמורה", "אין", "מוציאין", "מרה\"י", "זו", "לרה\"ר", "זו", "ואין", "מכניסין", "מרה\"ר", "זו", "לרה\"י", "זו", "ואם", "הוציא", "והכניס", "בשוגג", "חייב", "חטאת", "במזיד", "ענוש", "כרת", "ונסקל"]
def paragraph12 : List String := ["אבל", "ים", "ובקעה", "ואיסטוונית", "והכרמלית", "אינה", "לא", "כרה\"ר", "ולא", "כרה\"י", "ואין", "נושאין", "ונותנין", "בתוכה", "ואם", "נשא", "ונתן", "בתוכה", "פטור", "ואין", "מוציאין", "מתוכה", "לרה\"ר", "ולא", "מרה\"ר", "לתוכה", "ואין", "מכניסין", "מרה\"י", "לתוכה", "ולא", "מתוכה", "לרה\"י", "ואם", "הוציא", "והכניס", "פטור"]
def paragraph13 : List String := ["חצרות", "של", "רבים", "ומבואות", "שאינן", "מפולשין", "עירבו", "מותרין", "לא", "עירבו", "אסורים"]
def paragraph14 : List String := ["אדם", "עומד", "על", "האיסקופה", "נוטל", "מבע\"ה", "ונותן", "לו", "נוטל", "מעני", "ונותן", "לו", "ובלבד", "שלא", "יטול", "מבעה\"ב", "ונותן", "לעני", "מעני", "ונותן", "לבעה\"ב", "ואם", "נטל", "ונתן", "שלשתן", "פטורים"]
def paragraph15 : List String := ["אחרים", "אומרים", "איסקופה", "משמשת", "ב'", "רשויות", "בזמן", "שהפתח", "פתוח", "כלפנים", "פתח", "נעול", "כלחוץ", "ואם", "היתה", "איסקופה", "גבוהה", "י'", "ורחבה", "ד'", "ה\"ז", "רשות", "לעצמה."]
def paragraph16 : List String := ["אמר", "מר", "זו", "היא", "רה\"י", "למעוטי", "מאי", "למעוטי", "הא", "דר'", "יהודה", "דתני'", "יתר", "על", "כן", "א\"ר", "יהודה", "מי", "שיש", "לו", "ב'", "בתי'", "בשני", "צדי", "רה\"ר", "עושה"]
def context6ap6 : List String := ["מתקיף", "לה", "רב", "פפא", "הניחא", "לרבנן", "דאמרי", "צדי", "רה\"ר", "לאו", "כרה\"ר", "דמי", "אלא", "לר'", "אליעזר", "(בן", "יעקב)", "דאמר", "צדי", "רה\"ר", "כרה\"ר", "דמי", "מאי", "איכא", "למימר"]
def context6ap7 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרב", "איקא", "אימור", "דשמעת", "לר\"א", "(בן", "יעקב)", "דאמר", "צדי", "רה\"ר", "כרה\"ר", "דמי", "היכא", "דליכא", "חיפופי", "אבל", "היכא", "דאיכא", "חיפופי", "מי", "שמעת", "ליה", "הלכך", "להא", "דמיא"]
def context6bp1 : List String := ["לחי", "מכאן", "ולחי", "מכאן", "או", "קורה", "מכאן", "וקורה", "מכאן", "ונושא", "ונותן", "באמצע", "אמרו", "לו", "אין", "מערבין", "רשות", "הרבים", "בכך"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16

def sameObstacle (thisCarrier others : Bool) := thisCarrier && others
def independent (rise breadth : Nat) := decide (10 ≤ rise ∧ 4 ≤ breadth)
def threshold (rise breadth : Nat) (unlocked : Bool) : Nat :=
  if independent rise breadth then 2 else if unlocked then 1 else 0
def sanction (biblical deliberate joined : Bool) : Nat :=
  if biblical then (if deliberate then 3 else 2) else if joined then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context6ap6.drop 0).take 4 = ["מתקיף", "לה", "רב", "פפא"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((context6ap7.drop 1).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «eliezer-ben-yaakov-roadside» then decide ((context6ap6.drop 13).take 4 = ["לר'", "אליעזר", "(בן", "יעקב)"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 237).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem personalAndGeneral (e : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «eliezer-ben-yaakov-roadside» = true ∧
     (context6ap7.drop 19).take 7 = ["אבל", "היכא", "דאיכא", "חיפופי", "מי", "שמעת", "ליה"] ∧
     (words.drop 0).take 9 = ["אלא", "מידי", "דהוה", "אמעביר", "חפץ", "מתחלת", "ד'", "לסוף", "ד'"] ∧
     (words.drop 41).take 5 = ["הכא", "לכ\"ע", "מקום", "פטור", "הוא"] ∧
     (words.drop 46).take 9 = ["אלא", "מידי", "דהוה", "אמוציא", "מרה\"י", "לרה\"ר", "דרך", "צדי", "רה\"ר"]) ∧
    (sameObstacle true false = false ∧ (sameObstacle true e = true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem differentConsequences (b d : Bool) :
    ((words.drop 74).take 6 = ["חריץ", "שהוא", "עמוק", "י'", "ורחב", "ד'"] ∧
     (words.drop 118).take 3 = ["בשוגג", "חייב", "חטאת"] ∧
     (words.drop 125).take 5 = ["אבל", "ים", "ובקעה", "ואיסטוונית", "והכרמלית"] ∧
     (words.drop 168).take 5 = ["עירבו", "מותרין", "לא", "עירבו", "אסורים"]) ∧
    ((sanction b d true ≠ sanction b d false ↔ b = false) ∧ sanction false d false = 1 ∧ (sanction b d false ≥ 2 ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem thresholdTest (h w : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context6bp1.drop 12).take 7 = ["אמרו", "לו", "אין", "מערבין", "רשות", "הרבים", "בכך"] ∧
     (words.drop 194).take 5 = ["ואם", "נטל", "ונתן", "שלשתן", "פטורים"] ∧
     (words.drop 212).take 7 = ["ואם", "היתה", "איסקופה", "גבוהה", "י'", "ורחבה", "ד'"] ∧
     (words.drop 239).take 9 = ["מי", "שיש", "לו", "ב'", "בתי'", "בשני", "צדי", "רה\"ר", "עושה"]) ∧
    (threshold h w true = threshold h w false ↔ 10 ≤ h ∧ 4 ≤ w) := by
  refine ⟨by decide, ?_⟩
  unfold threshold independent
  split <;> simp_all

end Talmud.TheIntermediatePlaceAndTheThreshold
