import VerifiedTalmud.Catalog
/-! 69b:11, 69b:12–13, 69b:14–15. Rav Yehuda transmits Rav’s rulings. A proposed exception keyed to the thirteen covenants favors circumcision, one keyed to the specific penalty discussed here favors Passover. Either proposal leaves one setting uncovered by the other. Use the mishna’s broad animal list. Either sex remains possible, subject to the same three circumstances for the accompanying offering. Identify the exact exclusion set. Test the hypothesis that the accompanying offering is required even on Shabbat, in impurity or with ample meat. From the favorable case, dropping any single condition contradicts that prediction. -/
namespace Talmud.WhenTheFestivalOfferingAccompanies
open Catalog

def paragraph11 : List String := ["ואי", "אשמעינן", "מילה", "התם", "הוא", "דמכשירי", "מצוה", "לא", "דחו", "שבת", "דליכא", "כרת", "אבל", "פסח", "דאיכא", "כרת", "אימא", "לידחי", "צריכא:"]
def paragraph12 : List String := ["מתני׳", "אימתי", "מביא", "חגיגה", "עמו", "בזמן", "שהוא", "בא", "בחול", "בטהרה", "ובמועט", "ובזמן", "שהוא", "בא", "בשבת", "במרובה", "ובטומאה", "אין", "מביאין", "עמו", "חגיגה"]
def paragraph13 : List String := ["חגיגה", "היתה", "באה", "מן", "הצאן", "מן", "הבקר", "מן", "הכבשים", "ומן", "העזים", "מן", "הזכרים", "ומן", "הנקבות", "ונאכלת", "לשני", "ימים", "ולילה", "אחד:"]
def paragraph14 : List String := ["גמ׳", "מאי", "תנא", "דקתני", "חגיגה", "תנא", "הרכבתו", "והבאתו", "דלא", "דחי", "שבת", "וקתני", "נמי", "חגיגה", "דלא", "דחיא", "שבת", "והכי", "קאמר", "אימתי", "מביאין", "עמו", "חגיגה", "בזמן", "שהוא", "בא", "בחול", "בטהרה", "ובמועט"]
def paragraph15 : List String := ["א\"ר", "אשי", "שמע", "מינה", "חגיגת", "ארבעה", "עשר"]
def context69bp9 : List String := ["כלל", "אמר", "ר\"ע", "וכו':", "אמר", "רב", "יהודה", "אמר", "רב", "הלכה", "כר\"ע", "ותנן", "נמי", "גבי", "מילה", "כי", "האי", "גוונא", "כלל", "א\"ר", "עקיבא", "כל", "מלאכה", "שאפשר", "לעשותה", "מע\"ש", "אינה", "דוחה", "את", "השבת", "מילה", "שאי", "אפשר", "לעשותה", "מע\"ש", "דוחה", "את", "השבת", "ואמר", "רב", "יהודה", "אמר", "רב", "הלכה", "כר\"ע"]
def context69bp10 : List String := ["וצריכא", "דאי", "אשמעינן", "גבי", "פסח", "התם", "(דהוא", "מכשירי)", "מצוה", "לא", "דחו", "שבת", "משום", "דלא", "נכרתו", "עליה", "שלש", "עשרה", "בריתות", "אבל", "מילה", "דנכרתו", "עליה", "שלש", "עשרה", "בריתות", "אימא", "לידחי"]
def context70ap1 : List String := ["לאו", "חובה", "היא", "דאי", "סלקא", "דעתך", "חובה", "היא", "תיתי", "בשבת", "ותיתי", "במרובה", "ותיתי", "בטומאה"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15

def proposedOverride (covenants severe relySeverity : Bool) :=
  if relySeverity then severe else covenants
def accompanies (weekday pure small : Bool) := weekday && pure && small

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context69bp9.drop 4).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context69bp9.drop 7).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «rabbi-akiva» then decide ((context69bp9.drop 19).take 2 = ["א\"ר", "עקיבא"]) else
  if p = «rav-ashi» then decide ((words.drop 90).take 3 = ["אשי", "שמע", "מינה"]) else
  false

theorem neitherSuffices (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context69bp10.drop 20).take 6 = ["מילה", "דנכרתו", "עליה", "שלש", "עשרה", "בריתות"] ∧
     (words.drop 12).take 7 = ["אבל", "פסח", "דאיכא", "כרת", "אימא", "לידחי", "צריכא:"]) ∧
    (proposedOverride true false s ≠ proposedOverride false true s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem threeRequirements (w p s : Bool) :
    ((words.drop 24).take 6 = ["בזמן", "שהוא", "בא", "בחול", "בטהרה", "ובמועט"] ∧
     (words.drop 51).take 4 = ["מן", "הזכרים", "ומן", "הנקבות"]) ∧
    (accompanies w p s = false ↔ w = false ∨ p = false ∨ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> cases s <;> decide

theorem necessityTest (x : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context70ap1.drop 0).take 3 = ["לאו", "חובה", "היא"] ∧
     (words.drop 73).take 4 = ["חגיגה", "דלא", "דחיא", "שבת"] ∧
     (words.drop 91).take 5 = ["שמע", "מינה", "חגיגת", "ארבעה", "עשר"]) ∧
    (accompanies true x true = accompanies x true true ∧ accompanies x true true = accompanies true true x ∧ (accompanies x true true ≠ true ↔ x = false)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.WhenTheFestivalOfferingAccompanies
