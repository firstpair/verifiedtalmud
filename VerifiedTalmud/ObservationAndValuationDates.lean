import VerifiedTalmud.Catalog
/-! 18a:1–2, 18a:3–4, 18a:9–10, 18a:11–12, 18a:13, 18a:16. The temporary disqualification, including marriage followed by bereavement in the case described, does not count against a witness qualified at observation and testimony. Hold knowledge of the relevant matter fixed. The limitation to whoever knows selects these witnesses in the way a general address fails to do. Supply only the sex and age of the person valued. Later growth across a boundary cannot alter the table entry. Let the tariff differ between the vow and payment. The timing exception then gives different sums even when comparison is valid for another purpose. Model the first opinion with each threshold expressed as the final day of its lower band. This includes day thirty and the boundary years. Restrict comparison to the challenge in this passage. Redundant occurrences of year allow the analogy even when it changes direction from stringency to leniency. -/
namespace Talmud.ObservationAndValuationDates
open Catalog

def paragraph1 : List String := ["ואח\"כ", "מתה", "בתו", "פקח", "ונתחרש", "וחזר", "ונתפקח", "פתוח", "ונסתמא", "ואח\"כ", "נתפתח", "שפוי", "ונשתטה", "וחזר", "ונשתפה", "כשר", "זה", "הכלל", "כל", "שתחילתו", "וסופו", "בכשרות", "כשר"]
def paragraph2 : List String := ["שאני", "התם", "דאמר", "קרא", "(ויקרא", "ה,", "א)", "או", "ראה", "אם", "לא", "יגיד", "בראייה", "והגדה", "תלא", "רחמנא", "מילתא", "והא", "איכא", "ואלא", "והוא", "למה", "לי"]
def paragraph3 : List String := ["לכדתניא", "ראה", "סיאה", "של", "בני", "אדם", "עומדין", "ועידיו", "ביניהן", "ואמר", "משביעני", "עליכם", "אם", "יודעים", "אתם", "לי", "עדות", "שתבואו", "ותעידוני", "יכול", "יהו", "חייבין", "ת\"ל", "(ויקרא", "ה,", "א)", "והוא", "עד", "והרי", "לא", "ייחד", "עידיו"]
def paragraph4 : List String := ["יכול", "אפילו", "אמר", "כל", "מי", "ת\"ל", "והוא", "עד", "והרי", "ייחד", "עידיו:"]
def paragraph9 : List String := ["מתני׳", "השנים", "בנידר", "כיצד", "ילד", "שהעריך", "זקן", "נותן", "ערך", "זקן", "וזקן", "שהעריך", "את", "הילד", "נותן", "ערך", "ילד", "הערכין", "בנערך", "כיצד", "איש", "שהעריך", "האשה", "נותן", "ערך", "אשה", "ואשה", "שהעריכה", "איש", "נותנת", "ערך", "איש"]
def paragraph10 : List String := ["והערך", "בזמן", "הערך", "כיצד", "העריכו", "פחות", "מבן", "חמש", "ונעשה", "יתר", "על", "בן", "חמש", "פחות", "מבן", "עשרים", "ונעשה", "יתר", "על", "בן", "עשרים", "נותן", "בזמן", "הערך:"]
def paragraph11 : List String := ["גמ׳", "ת\"ר", "אתה", "הקשית", "דמים", "לערכין", "מרגלית", "לקלים", "ולידון", "בכבודו"]
def paragraph12 : List String := ["יכול", "נקיש", "ערכין", "לדמים", "שיתן", "כשעת", "נתינה", "ת\"ל", "(ויקרא", "כז,", "יב)", "כערכך", "(כן)", "יקום", "אינו", "נותן", "אלא", "בזמן", "הערך:"]
def paragraph13 : List String := ["מתני׳", "יום", "שלשים", "כלמטה", "הימנה", "שנת", "חמש", "ושנת", "עשרים", "כלמטה", "מהם", "שנאמר", "(ויקרא", "כז,", "ז)", "ואם", "מבן", "ששים", "שנה", "ומעלה", "הרי", "אנו", "למדים", "בכולן", "משנת", "ששים", "מה", "שנת", "ששים", "כלמטה", "הימנה", "אף", "שנת", "חמש", "ושנת", "עשרים", "כלמטה", "הימנה"]
def paragraph16 : List String := ["גמ׳", "מופנה", "דאי", "לא", "מופנה", "איכא", "למיפרך", "כדפרכינן", "שנה", "שנה", "יתירי", "כתיבי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph16
def context17bp17 : List String := ["וכי", "תימא", "הכי", "נמי", "והא", "תניא", "היה", "יודע", "לו", "בעדות", "עד", "שלא", "נעשה", "חתנו", "ונעשה", "חתנו", "פקח", "ונתחרש", "פתוח", "ונסתמא", "שפוי", "ונשתטה", "הרי", "זה", "פסול", "אבל", "היה", "יודע", "לו", "עדות", "עד", "שלא", "נעשה", "חתנו", "ונעשה", "חתנו"]
def context18ap15 : List String := ["ת\"ל", "שנה", "שנה", "לגזירה", "שוה", "מה", "שנה", "האמורה", "בשנת", "ששים", "כלמטה", "אף", "שנה", "האמורה", "משנת", "חמש", "ושנת", "עשרים", "כלמטה", "ממנו", "בין", "להקל", "ובין", "להחמיר", "ר\"א", "אומר", "עד", "שיהו", "יתירות", "על", "השנים", "חדש", "ויום", "אחד:"]
def eligible (seen _middle told : Bool) := seen && told
def selected (general knows limited : Bool) := knows && (!general || limited)
def valueAt (table : Nat → Bool → Nat) (initial _later : Nat) (female : Bool) := table initial female
def lowerBand (ageDays endDays : Nat) := decide (ageDays ≤ endDays)
def analogy (spare challenge : Bool) := spare || !challenge

theorem bothEndpoints (a b : Bool) :
    ((words.drop 18).take 5 = ["כל", "שתחילתו", "וסופו", "בכשרות", "כשר"] ∧
     (words.drop 35).take 2 = ["בראייה", "והגדה"]) ∧
    (((context17bp17.drop 26).take 10 = ["היה", "יודע", "לו", "עדות", "עד", "שלא", "נעשה", "חתנו", "ונעשה", "חתנו"]) ∧ (eligible a true b = eligible a false b ∧ eligible a false b = (a && b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem knowingMembers  :
    ((words.drop 74).take 4 = ["והרי", "לא", "ייחד", "עידיו"] ∧
     (words.drop 86).take 3 = ["והרי", "ייחד", "עידיו:"]) ∧
    (selected true true false = false ∧ selected true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem whoseAttributes (table : Nat → Bool → Nat) (initial _later : Nat) (female : Bool) :
    ((words.drop 90).take 3 = ["השנים", "בנידר", "כיצד"] ∧
     (words.drop 142).take 3 = ["נותן", "בזמן", "הערך:"]) ∧
    (valueAt table initial later female = table initial female) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem paymentDistinction (t : Nat → Bool → Nat) (x y : Nat) (f : Bool) :
    ((words.drop 147).take 4 = ["אתה", "הקשית", "דמים", "לערכין"] ∧
     (words.drop 169).take 5 = ["אינו", "נותן", "אלא", "בזמן", "הערך:"]) ∧
    (t x f ≠ t y f → valueAt t x y f ≠ t y f) := by
  refine ⟨by decide, ?_⟩
  exact fun h => h

theorem boundaryIncluded (k : Nat) :
    ((words.drop 175).take 4 = ["יום", "שלשים", "כלמטה", "הימנה"]) ∧
    (lowerBand k k = true ∧ lowerBand (k+1) k = false) := by
  refine ⟨by decide, ?_⟩
  simp [lowerBand]

theorem freeYear  :
    ((words.drop 220).take 4 = ["שנה", "שנה", "יתירי", "כתיבי"]) ∧
    (((context18ap15.drop 1).take 4 = ["שנה", "שנה", "לגזירה", "שוה"]) ∧ (analogy false true = false ∧ analogy true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ObservationAndValuationDates
