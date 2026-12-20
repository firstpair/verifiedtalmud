import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 101b:3–5, 101b:11–12, 101b:15, 101b:16–18. The shortage argument alone cannot explain the city clause. Read the periods as notice following Rav Yehuda and count complete advance days before the festival. Rav Asi’s one-day overlap occurs already at twenty-nine, with reciprocal notice in the baraita. Transfer by sale, inheritance or gift alone gives no better standing. In the separate wedding case, model the urgent need exception as available only where advance warning was impossible, as in the collapsed-house comparison. For comparison use twelve nominal months per year. The three-year period for bakers and dyers triples the ordinary shop period, adding two such years. Within the listed examples the landlord supplies skilled work like fitting a door, while the tenant supplies the ladder. For the stated residue rule what matters is origin at the tenant’s oven or stove. The next discussion specifies the courtyard. -/
namespace Talmud.NoticeAndRepairsInRentalHousing
open Catalog

def paragraph3 : List String := ["מתני׳", "המשכיר", "בית", "לחבירו", "בימות", "הגשמים", "אינו", "יכול", "להוציאו", "מן", "החג", "ועד", "הפסח", "בימות", "החמה", "שלשים", "יום", "ובכרכים", "אחד", "ימות", "החמה", "ואחד", "ימות", "הגשמים", "שנים", "עשר", "חדש", "ובחנויות", "אחד", "עיירות", "ואחד", "כרכים", "שנים", "עשר", "חדש", "רשב\"ג", "אומר", "חנות", "של", "נחתומים", "ושל", "צבעים", "שלש", "שנים:"]
def paragraph4 : List String := ["גמ׳", "מ\"ש", "ימות", "הגשמים", "דכי", "אגר", "איניש", "ביתא", "בימות", "הגשמים", "אגר", "לכולהו", "ימות", "הגשמים", "ימות", "החמה", "נמי", "דכי", "אגר", "איניש", "ביתא", "לכולהו", "ימות", "החמה", "אגר", "אלא", "בימות", "הגשמים", "היינו", "טעמא", "דלא", "שכיח", "ביתא", "למיגר"]
def paragraph5 : List String := ["אימא", "סיפא", "בכרכים", "אחד", "ימות", "החמה", "ואחד", "ימות", "הגשמים", "שנים", "עשר", "חדש", "ואילו", "מלו", "ליה", "יומי", "שכירות", "בימות", "הגשמים", "מפיק", "ליה", "ואמאי", "הא", "לא", "שכיח", "ביתא", "למיגר"]
def paragraph11 : List String := ["זבניה", "או", "אורתיה", "או", "יהביה", "במתנה", "א\"ל", "לא", "עדיפת", "מגברא", "דאתית", "מיניה"]
def paragraph12 : List String := ["כלליה", "לבריה", "חזינן", "אי", "הוה", "אפשר", "לאודועיה", "איבעי", "ליה", "לאודועיה", "ואי", "לא", "א\"ל", "לא", "עדיפת", "מינאי"]
def paragraph15 : List String := ["רשב\"ג", "אומר", "של", "נחתומים", "ושל", "צבעין", "שלש", "שנים:", "תנא", "מפני", "שהקיפן", "מרובה:"]
def paragraph16 : List String := ["מתני׳", "המשכיר", "בית", "לחבירו", "המשכיר", "חייב", "בדלת", "בנגר", "ובמנעול", "ובכל", "דבר", "שמעשה", "אומן", "אבל", "דבר", "שאינו", "מעשה", "אומן", "השוכר", "עושהו"]
def paragraph17 : List String := ["הזבל", "של", "בעל", "הבית", "ואין", "לשוכר", "אלא", "היוצא", "מן", "התנור", "ומן", "הכירים", "בלבד:"]
def paragraph18 : List String := ["גמ׳", "תנו", "רבנן", "המשכיר", "בית", "לחבירו", "משכיר", "חייב", "להעמיד", "לו", "דלתות", "לפתוח", "לו", "חלונות", "לחזק", "לו", "תקרה", "לסמוך", "לו", "קורה", "ושוכר", "חייב", "לעשות", "לו", "סולם", "לעשות", "לו", "מעקה", "לעשות", "לו", "מרזב", "ולהטיח", "את", "גגו"]
def context101bp6 : List String := ["אמר", "רב", "יהודה", "להודיע", "קתני", "וה\"ק", "המשכיר", "בית", "לחבירו", "סתם", "אין", "יכול", "להוציאו", "בימות", "הגשמים", "מחג", "ועד", "הפסח", "אלא", "א\"כ", "הודיעו", "שלשים", "יום", "מעיקרא"]
def context101bp8 : List String := ["אמר", "רב", "אסי", "אם", "נכנס", "יום", "אחד", "בימות", "הגשמים", "אינו", "יכול", "להוציאו", "מן", "החג", "עד", "הפסח", "והא", "אנן", "שלשים", "יום", "קאמר", "הכי", "קאמר", "אם", "נכנס", "יום", "אחד", "בימות", "הגשמים", "מהני", "שלשים", "יום", "אינו", "יכול", "להוציאו", "מן", "החג", "ועד", "הפסח"]
def context101bp7 : List String := ["תניא", "נמי", "הכי", "כשאמרו", "שלשים", "וכשאמרו", "שנים", "עשר", "חדש", "לא", "אמרו", "אלא", "להודיעו", "וכשם", "שמשכיר", "צריך", "להודיע", "כך", "שוכר", "צריך", "להודיע", "דאמר", "ליה", "אי", "אודעתן", "הוה", "טרחנא", "ומותיבנא", "ביה", "איניש", "מעליא"]
def context101bp10 : List String := ["פשיטא", "נפל", "ליה", "ביתא", "א\"ל", "לא", "עדיפת", "מינאי"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph11 ++ paragraph12 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18

def missingDays (daysBefore : Nat) := 30 - daysBefore
def urgent (familyNeed couldNotify : Bool) := familyNeed && !couldNotify
def shopMonths (creditHeavy : Bool) : Nat := if creditHeavy then 3*12 else 12
def landlord (repair artisan fromOven : Bool) := if repair then artisan else !fromOven

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 35).take 1 = ["רשב\"ג"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context101bp6.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-asi-notice» then decide ((context101bp8.drop 0).take 3 = ["אמר", "רב", "אסי"]) else
  false

theorem winter (d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-asi-notice» = true ∧
     (context101bp7.drop 13).take 8 = ["וכשם", "שמשכיר", "צריך", "להודיע", "כך", "שוכר", "צריך", "להודיע"] ∧
     (words.drop 13).take 4 = ["בימות", "החמה", "שלשים", "יום"] ∧
     (words.drop 74).take 4 = ["דלא", "שכיח", "ביתא", "למיגר"] ∧
     (words.drop 90).take 9 = ["ואילו", "מלו", "ליה", "יומי", "שכירות", "בימות", "הגשמים", "מפיק", "ליה"]) ∧
    ((0 < missingDays d ↔ d < 30) ∧ missingDays 29 = 1 ∧ missingDays 30 = 0) := by
  refine ⟨by decide, ?_⟩
  unfold missingDays
  omega

theorem changeOfOwner (possible : Bool) :
    ((context101bp10.drop 1).take 3 = ["נפל", "ליה", "ביתא"] ∧
     (words.drop 112).take 5 = ["לא", "עדיפת", "מגברא", "דאתית", "מיניה"] ∧
     (words.drop 120).take 7 = ["אי", "הוה", "אפשר", "לאודועיה", "איבעי", "ליה", "לאודועיה"]) ∧
    (urgent false possible = false ∧ (urgent true possible = true ↔ possible = false)) := by
  refine ⟨by decide, ?_⟩
  cases possible <;> decide

theorem shopCredit :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 135).take 6 = ["של", "נחתומים", "ושל", "צבעין", "שלש", "שנים:"] ∧
     (words.drop 142).take 3 = ["מפני", "שהקיפן", "מרובה:"]) ∧
    (shopMonths true = 3 * shopMonths false ∧ shopMonths true - shopMonths false = 24) := by
  refine ⟨by decide, ?_⟩
  decide

theorem twoDivisions (artisan oven : Bool) :
    ((words.drop 154).take 4 = ["ובכל", "דבר", "שמעשה", "אומן"] ∧
     (words.drop 169).take 9 = ["ואין", "לשוכר", "אלא", "היוצא", "מן", "התנור", "ומן", "הכירים", "בלבד:"] ∧
     (words.drop 184).take 5 = ["משכיר", "חייב", "להעמיד", "לו", "דלתות"] ∧
     (words.drop 198).take 5 = ["ושוכר", "חייב", "לעשות", "לו", "סולם"]) ∧
    (landlord true artisan oven = artisan ∧ landlord false artisan oven = !oven) := by
  refine ⟨by decide, ?_⟩
  cases artisan <;> cases oven <;> decide

end Talmud.NoticeAndRepairsInRentalHousing
