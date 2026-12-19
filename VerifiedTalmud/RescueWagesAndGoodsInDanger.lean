import VerifiedTalmud.Catalog
/-! 115b:1–9. In both bargains the special agreement substitutes the value given up for ordinary wages. For the donkeys take the values in dinars and assume a wage under one hundred. The press hoop preserves contents and the threatened money can still be recovered with difficulty. Separate that issue from suitability for sprinkling in the ten-barrel objection. For exposed liquid test the subsequent covered-vessel answer on Rabbi Nehemya’s historical account. This tests possible use only. -/
namespace Talmud.RescueWagesAndGoodsInDanger
open Catalog

def paragraph1 : List String := ["אין", "לו", "אלא", "שכרו", "ואם", "אמר", "אציל", "את", "שלך", "ואתה", "נותן", "לי", "דמי", "שלי", "חייב", "ליתן", "לו"]
def paragraph2 : List String := ["שטף", "נחל", "חמורו", "וחמור", "חבירו", "שלו", "יפה", "מנה", "ושל", "חבירו", "מאתים", "והניח", "זה", "את", "שלו", "והציל", "את", "של", "חבירו", "אין", "לו", "אלא", "שכרו", "ואם", "אמר", "לו", "אני", "אציל", "את", "שלך", "ואתה", "נותן", "לי", "את", "שלי", "חייב", "ליתן", "לו:"]
def paragraph3 : List String := ["גמ׳", "ואמאי", "לימא", "ליה", "מהפקירא", "קא", "זכינא", "מי", "לא", "תניא", "הרי", "שהיה", "טעון", "כדי", "יין", "וכדי", "שמן", "וראה", "שהן", "משתברות", "לא", "יאמר", "הרי", "זה", "תרומה", "ומעשר", "על", "פירות", "שיש", "לי", "בתוך", "ביתי", "ואם", "אמר", "לא", "אמר", "כלום"]
def paragraph4 : List String := ["כדא\"ר", "ירמיה", "כשעקל", "בית", "הבד", "כרוך", "עליה", "ה\"נ", "כשעקל", "בית", "הבד", "כרוך", "עליה"]
def paragraph5 : List String := ["ואם", "אמר", "לא", "אמר", "כלום", "והתניא", "מי", "שבא", "בדרך", "ומעות", "בידו", "ואנס", "כנגדו", "לא", "יאמר", "הרי", "פירות", "שיש", "לי", "בתוך", "ביתי", "מחוללים", "על", "מעות", "הללו", "ואם", "אמר", "דבריו", "קיימין"]
def paragraph6 : List String := ["הכא", "במאי", "עסקינן", "בשיכול", "להציל", "אי", "בשיכול", "להציל", "לכתחלה", "אמאי", "לא", "יאמר", "בשיכול", "להציל", "על", "ידי", "הדחק"]
def paragraph7 : List String := ["וכל", "היכא", "דאיכא", "הפסידא", "לכתחלה", "לא", "יאמר", "והתניא", "הרי", "שהיו", "לו", "עשר", "חביות", "של", "טבל", "טמא", "וראה", "אחת", "מהן", "שנשברה", "או", "שנתגלתה", "אומר", "הרי", "היא", "תרומת", "מעשר", "על", "תשע", "חברותיה", "ובשמן", "לא", "יעשה", "כן", "מפני", "הפסד", "כהן"]
def paragraph8 : List String := ["א\"ר", "ירמיה", "כשעקל", "בית", "הבד", "כרוך", "עליה", "בשלמא", "שנשברה", "חזיא", "אלא", "נתגלתה", "למאי", "חזיא"]
def paragraph9 : List String := ["וכ\"ת", "חזיא", "לזילוף", "והתניא", "מים", "שנתגלו", "הרי", "זה", "לא", "ישפכם", "ברשות", "הרבים", "ולא", "יגבל", "בהן", "את", "הטיט", "ולא", "ירבץ", "בהן", "את", "הבית", "ולא", "ישקה", "מהם", "את", "בהמתו", "ולא", "בהמת", "חבירו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def context115ap28 : List String := ["מתני׳", "זה", "בא", "בחביתו", "של", "יין", "וזה", "בא", "בכדו", "של", "דבש", "נסדקה", "חבית", "של", "דבש", "ושפך", "זה", "את", "יינו", "והציל", "את", "הדבש", "לתוכו"]
def context115bp4 : List String := ["כדא\"ר", "ירמיה", "כשעקל", "בית", "הבד", "כרוך", "עליה", "ה\"נ", "כשעקל", "בית", "הבד", "כרוך", "עליה"]
def context115bp10 : List String := ["דעבר", "לה", "במסננת", "כר'", "נחמיה", "דתניא", "מסננת", "יש", "בה", "משום", "גילוי", "אמר", "רבי", "נחמיה", "אימתי", "בזמן", "שהתחתונה", "מגולה", "אבל", "בזמן", "שהתחתונה", "מכוסה", "אף", "על", "פי", "שהעליונה", "מגולה", "אין", "בה", "משום", "גילוי", "לפי", "שארס", "של", "נחש", "דומה", "לספוג", "וצף", "ועומד", "במקומו"]
def owed (agreed : Bool) (own wage : Nat) := if agreed then own else wage
def usable (recoverable exposed screened : Bool) := recoverable && (!exposed || screened)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context115bp4.drop 0).take 2 = ["כדא\"ר", "ירמיה"]) else
  if p = «rabbi-nehemiyah» then decide ((context115bp10.drop 12).take 2 = ["רבי", "נחמיה"]) else
  false

theorem textualCase (w : Nat) :
    ((words.drop 0).take 4 = ["אין", "לו", "אלא", "שכרו"] ∧
     (words.drop 19).take 9 = ["חמורו", "וחמור", "חבירו", "שלו", "יפה", "מנה", "ושל", "חבירו", "מאתים"] ∧
     (words.drop 47).take 5 = ["ואתה", "נותן", "לי", "את", "שלי"]) ∧
    (((context115ap28.drop 15).take 8 = ["ושפך", "זה", "את", "יינו", "והציל", "את", "הדבש", "לתוכו"]) ∧ (w < 100 → owed false 100 w < owed true 100 w ∧ owed true 100 w < 200)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [owed]

theorem consequence (r s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 59).take 3 = ["מהפקירא", "קא", "זכינא"] ∧
     (words.drop 94).take 5 = ["כשעקל", "בית", "הבד", "כרוך", "עליה"] ∧
     (words.drop 116).take 2 = ["ואנס", "כנגדו"] ∧
     (words.drop 146).take 5 = ["בשיכול", "להציל", "על", "ידי", "הדחק"] ∧
     (words.drop 174).take 7 = ["הרי", "היא", "תרומת", "מעשר", "על", "תשע", "חברותיה"] ∧
     (words.drop 199).take 3 = ["נתגלתה", "למאי", "חזיא"] ∧
     (words.drop 219).take 5 = ["ולא", "ירבץ", "בהן", "את", "הבית"]) ∧
    (((context115bp10.drop 18).take 4 = ["אבל", "בזמן", "שהתחתונה", "מכוסה"]) ∧ ((usable r false s = r) ∧ (usable r true s = true ↔ r = true ∧ s = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.RescueWagesAndGoodsInDanger
