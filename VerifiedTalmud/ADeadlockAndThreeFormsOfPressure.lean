import VerifiedTalmud.Catalog
/-! 47b:8, 47b:17, 47b:21. The challenge to Rabbi Ḥiyya produces opposite inferences about one against one. Under Rabbi Neḥemya’s majority approach for the witnesses under discussion the strict comparisons leave a tie unassigned. Take fear and favoritism to represent the two constraints quoted in the critique. A fear-only test misses one combination. Represent pressure from merchandise, dependence on favors and refusal of loans separately. Count reported defects remaining if the first alone is removed. No historical causal claim follows. -/
namespace Talmud.ADeadlockAndThreeFormsOfPressure
open Catalog

def paragraph8 : List String := ["וליטעמיך", "אימא", "סיפא", "שנים", "אומרים", "ראינו", "ועד", "אחד", "אומר", "לא", "ראיתם", "לא", "היו", "עורפין", "הא", "חד", "וחד", "היו", "עורפין"]
def paragraph17 : List String := ["משרבו", "בעלי", "הנאה", "נתעותו", "הדינין", "ונתקלקלו", "המעשים", "ואין", "נוח", "בעולם", "משרבו", "רואי", "פנים", "בדין", "בטל", "(דברים", "א,", "יז)", "לא", "תגורו", "ופסק", "לא", "תכירו", "ופרקו", "עול", "שמים", "ונתנו", "עליהם", "עול", "בשר", "ודם"]
def paragraph21 : List String := ["משרבו", "מטילי", "מלאי", "על", "בעלי", "בתים", "רבה", "השוחד", "והטיית", "משפט", "ופסקה", "טובה", "משרבו", "מקבלני", "טובתך", "ומחזקני", "טובותיך", "רבו", "(שופטים", "יז,", "ו)", "איש", "הישר", "בעיניו", "יעשה", "שפלים", "הוגבהו", "והגבוהים", "הושפלו", "ומלכותא", "אזלא", "ונולא", "משרבו", "צרי", "עין", "וטורפי", "טרף", "רבו", "מאמצי", "הלב", "וקופצי", "ידים", "מלהלוות", "ועברו", "על", "מה", "שכתוב", "בתורה", "(דברים", "טו,", "ט)", "השמר", "לך", "פן", "וגו'"]
def context47bp7 : List String := ["תנן", "עד", "אחד", "אומר", "ראיתי", "את", "ההורג", "ושנים", "אומרים", "לא", "ראית", "היו", "עורפין", "הא", "חד", "וחד", "לא", "היו", "עורפין", "תיובתא", "דרבי", "חייא"]
def context47bp9 : List String := ["אלא", "מתני'", "כולה", "בפסולי", "עדות", "וכדרבי", "נחמיה", "דאמר", "כל", "מקום", "שהאמינה", "תורה", "עד", "אחד", "הלך", "אחר", "רוב", "דעות", "ועשו", "שתי", "נשים", "באיש", "אחד", "כשני", "אנשים", "באיש", "אחד"]
def words : List String := paragraph8 ++ paragraph17 ++ paragraph21

def impartial (fear favor : Bool) := !fear && !favor
def barriers (pressure debt closedHand : Bool) := [pressure,debt,closedHand].count true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((context47bp7.drop 19).take 3 = ["תיובתא", "דרבי", "חייא"]) else
  if p = «rabbi-nehemiyah» then decide ((context47bp9.drop 5).take 2 = ["וכדרבי", "נחמיה"]) else
  false

theorem oppositeInferences (a b : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (context47bp7.drop 13).take 6 = ["הא", "חד", "וחד", "לא", "היו", "עורפין"] ∧
     (context47bp9.drop 14).take 4 = ["הלך", "אחר", "רוב", "דעות"] ∧
     (words.drop 3).take 8 = ["שנים", "אומרים", "ראינו", "ועד", "אחד", "אומר", "לא", "ראיתם"] ∧
     (words.drop 14).take 5 = ["הא", "חד", "וחד", "היו", "עורפין"]) ∧
    ((¬ (a < b) ∧ ¬ (b < a) ↔ a = b) ∧ ¬ (1 < 1)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem twoConstraints (f p : Bool) :
    ((words.drop 29).take 4 = ["משרבו", "רואי", "פנים", "בדין"] ∧
     (words.drop 37).take 5 = ["לא", "תגורו", "ופסק", "לא", "תכירו"]) ∧
    (impartial f p ≠ !f ↔ f = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

theorem separateComplaints (d h : Bool) :
    ((words.drop 56).take 4 = ["רבה", "השוחד", "והטיית", "משפט"] ∧
     (words.drop 62).take 3 = ["משרבו", "מקבלני", "טובתך"] ∧
     (words.drop 90).take 3 = ["וקופצי", "ידים", "מלהלוות"]) ∧
    ((barriers false d h = 0 ↔ d = false ∧ h = false) ∧ barriers true d h = barriers false d h + 1) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

end Talmud.ADeadlockAndThreeFormsOfPressure
