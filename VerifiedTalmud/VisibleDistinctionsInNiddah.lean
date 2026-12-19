import VerifiedTalmud.Catalog
import VerifiedTalmud.CountingBeforeImmersion
/-! 34a:1, 34a:2, 34a:3–4, 34a:5–6, 34a:7–8, 34a:10–12, 34a:13. Rava invokes the festival for the marketplace incident. For the narrow question of trust concerning ritual purity the special treatment then overrides the ordinary distinction. In the first two cases Beit Shammai regard the blood as pure. Beit Hillel assign the rule of the specified fluids. Compare the later discussion at 35b. For birth without immersion the schools differ on dry blood. For birth with ziva before the count they agree also when dry. The argument for Beit Shammai considers equating the decree with scriptural law or suggesting a moisture distinction within that law. Check that exempting blood leaves a distinction from the other fluids. Keep the decree for the frequent cases and use the other as the distinguishing exception. Test the direction of this contrast. The decree is attached here to the discharge independent of an act. The other is left as a marker to avoid burning sacred items on this basis. Test the alternative reading in which a rabbinic restriction can coexist with scriptural purity. Only absence at both levels gives the proposed full support. -/
namespace Talmud.VisibleDistinctionsInNiddah
open Catalog

def paragraph1 : List String := ["רגל", "הוה", "וטומאת", "עם", "הארץ", "ברגל", "כטהרה", "שוינהו", "רבנן", "דכתיב", "(שופטים", "כ,", "יא)", "ויאסף", "כל", "איש", "ישראל", "אל", "העיר", "כאיש", "אחד", "חברים", "הכתוב", "עשאן", "כולן", "חברים"]
def paragraph2 : List String := ["מתני׳", "דם", "עובדת", "כוכבים", "ודם", "טהרה", "של", "מצורעת", "ב\"ש", "מטהרים", "ובית", "הלל", "אומרים", "כרוקה", "וכמימי", "רגליה"]
def paragraph3 : List String := ["דם", "היולדת", "שלא", "טבלה", "ב\"ש", "אומרים", "כרוקה", "וכמימי", "רגליה", "וב\"ה", "אומרים", "מטמא", "לח", "ויבש"]
def paragraph4 : List String := ["ומודים", "ביולדת", "בזוב", "שהיא", "מטמאה", "לח", "ויבש"]
def paragraph5 : List String := ["גמ׳", "ולית", "להו", "לב\"ש", "(ויקרא", "טו,", "ב)", "דבר", "אל", "בני", "ישראל", "ואמרת", "אליהם", "איש", "איש", "כי", "יהיה", "זב", "בני", "ישראל", "מטמאין", "בזיבה", "ואין", "העובדי", "כוכבים", "מטמאין", "בזיבה", "אבל", "גזרו", "עליהן", "שיהו", "כזבין", "לכל", "דבריהם"]
def paragraph6 : List String := ["אמרי", "לך", "ב\"ש", "(ההוא", "בזכרים", "איתמר", "דאי", "בנקבות)", "היכי", "לעביד", "ליטמא", "לח", "ויבש", "עשיתו", "כשל", "תורה", "ליטמי", "לח", "ולא", "ליטמי", "יבש", "חלקת", "בשל", "תורה"]
def paragraph7 : List String := ["אי", "הכי", "רוקה", "ומימי", "רגליה", "נמי", "כיון", "דעבדינן", "היכרא", "בדמה", "מידע", "ידיע", "דרוקה", "ומימי", "רגליה", "דרבנן"]
def paragraph8 : List String := ["ולעביד", "היכרא", "ברוקה", "ומימי", "רגליה", "ולטמויי", "לדמה", "רוקה", "ומימי", "רגליה", "דשכיחי", "גזרו", "בהו", "רבנן", "דמה", "דלא", "שכיחא", "לא", "גזרו", "ביה", "רבנן"]
def paragraph10 : List String := ["זובו", "טמא", "אפילו", "לב\"ש", "דהא", "איכא", "למעבד", "היכרא", "בקריו"]
def paragraph11 : List String := ["קריו", "טהור", "אפי'", "לב\"ה", "עבוד", "ביה", "רבנן", "היכרא", "כי", "היכי", "דלא", "לשרוף", "עליה", "תרומה", "וקדשים"]
def paragraph12 : List String := ["ולעביד", "היכרא", "בזובו", "ולטמויי", "לקריו", "זובו", "דלא", "תלי", "במעשה", "גזרו", "ביה", "רבנן", "קריו", "דתלי", "במעשה", "לא", "גזרו", "ביה", "רבנן"]
def paragraph13 : List String := ["לימא", "מסייע", "ליה", "עובדת", "כוכבים", "שפלטה", "שכבת", "זרע", "מישראל", "טמאה", "ובת", "ישראל", "שפלטה", "שכבת", "זרע", "מן", "העובד", "כוכבי'", "טהורה", "מאי", "לאו", "טהורה", "גמורה", "לא", "טהורה", "מדאורייתא", "טמאה", "מדרבנן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def context34ap9 : List String := ["אמר", "רבא", "זובו", "טמא", "אפילו", "לב\"ש", "קריו", "טהור", "אפילו", "לב\"ה"]
def context33bp21 : List String := ["ותיפוק", "ליה", "משום", "צנורא", "דעם", "הארץ", "אמר", "אביי", "בצדוקי", "חבר", "אמר", "רבא", "צדוקי", "חבר", "בועל", "נדה", "משוית", "ליה", "אלא", "אמר", "רבא"]
def trusted (festival usual : Bool) := festival || usual
def firstCase (moist hillel : Bool) := moist && hillel
def mark (bodyFluid blood : Bool) := bodyFluid && !blood
def decree (actRequired : Bool) := !actRequired
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context34ap9.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem festival (usual : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["רגל", "הוה"] ∧
     (words.drop 22).take 4 = ["הכתוב", "עשאן", "כולן", "חברים"]) ∧
    (((context33bp21.drop 18).take 3 = ["אלא", "אמר", "רבא"]) ∧ (trusted true usual = true ∧ trusted false usual = usual)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases usual <;> decide

theorem first (moist : Bool) :
    ((words.drop 27).take 7 = ["דם", "עובדת", "כוכבים", "ודם", "טהרה", "של", "מצורעת"] ∧
     (words.drop 35).take 7 = ["מטהרים", "ובית", "הלל", "אומרים", "כרוקה", "וכמימי", "רגליה"]) ∧
    (firstCase moist true ≠ firstCase moist false ↔ moist = true) := by
  refine ⟨by decide, ?_⟩
  cases moist <;> decide

theorem second (h : Bool) :
    ((words.drop 42).take 4 = ["דם", "היולדת", "שלא", "טבלה"] ∧
     (words.drop 56).take 7 = ["ומודים", "ביולדת", "בזוב", "שהיא", "מטמאה", "לח", "ויבש"]) ∧
    (CountingBeforeImmersion.ordinary false h = h ∧ CountingBeforeImmersion.appliesDry false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem marker  :
    ((words.drop 90).take 7 = ["אבל", "גזרו", "עליהן", "שיהו", "כזבין", "לכל", "דבריהם"] ∧
     (words.drop 107).take 6 = ["ליטמא", "לח", "ויבש", "עשיתו", "כשל", "תורה"] ∧
     (words.drop 118).take 3 = ["חלקת", "בשל", "תורה"]) ∧
    (mark true (firstCase true false) = true ∧ mark true (firstCase true true) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem frequency (frequent : Bool) :
    ((words.drop 127).take 4 = ["כיון", "דעבדינן", "היכרא", "בדמה"] ∧
     (words.drop 147).take 4 = ["דשכיחי", "גזרו", "בהו", "רבנן"] ∧
     (words.drop 151).take 3 = ["דמה", "דלא", "שכיחא"]) ∧
    (mark frequent (!frequent) = frequent) := by
  refine ⟨by decide, ?_⟩
  cases frequent <;> decide

theorem discharges  :
    (inPassage «rava» = true ∧
     (words.drop 158).take 4 = ["זובו", "טמא", "אפילו", "לב\"ש"] ∧
     (words.drop 175).take 7 = ["כי", "היכי", "דלא", "לשרוף", "עליה", "תרומה", "וקדשים"] ∧
     (words.drop 187).take 4 = ["זובו", "דלא", "תלי", "במעשה"] ∧
     (words.drop 194).take 3 = ["קריו", "דתלי", "במעשה"]) ∧
    (decree false = true ∧ decree true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem qualifiedPurity (restricted : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 201).take 3 = ["לימא", "מסייע", "ליה"] ∧
     (words.drop 225).take 4 = ["טהורה", "מדאורייתא", "טמאה", "מדרבנן"]) ∧
    ((true && !restricted) = true ↔ restricted = false) := by
  refine ⟨by decide, ?_⟩
  cases restricted <;> decide

end Talmud.VisibleDistinctionsInNiddah
