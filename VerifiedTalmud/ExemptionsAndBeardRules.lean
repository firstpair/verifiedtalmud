import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35b:1, 35b:2–6, 35b:8–9, 35b:10–12, 35b:13–15, 35b:16–18, 35b:19. Distinguish the three proposed grounds for equal treatment. The lost life may supply a special reason for ransom. Even with that case given, equality for penalties and civil judgments needs both further premises. The sons of Aaron clause supplies one exemption. For rounding and destroying, read the juxtaposition as coupling liability. The change to the singular supplies a textual argument even in the challenge involving actual hair growth. The model holds the pairing fixed and varies legal inclusion. The proposal about the sons of Aaron would carry an exclusion into the beard law by continuity. If the subject has changed, the independent analogy is needed to secure that premise. Treat scissors as shaving without destruction and plucking as destruction without shaving. A razor satisfies both. The additional wording about the corner supports a second inference, so this use need not exhaust the analogy. Mar Zutra’s revised application concerns purification of the affected beard. With susceptibility given, splitting the subjects of the verse could still block the conclusion. The teaching rejects that split. Model a site with or without hair. Cutting is possible in either place, a bald patch only in one. Issi connects the narrower scope of persons with the narrower act. The objection needs scratching to be distinct. Issi treats scratching and cutting as one prohibition, as completed at the top of 36a. That blocks reserving the inclusive term for scratching alone. -/
namespace Talmud.ExemptionsAndBeardRules
open Catalog

def paragraph1 : List String := ["איש", "דבר", "מצות", "אין", "אשה", "לא", "ואי", "אשמעינן", "הא", "משום", "דאיכא", "איבוד", "נשמה", "חס", "רחמנא", "עלה", "אבל", "הנך", "תרתי", "אימא", "לא", "צריכא:"]
def paragraph2 : List String := ["חוץ", "מבל", "תקיף", "ובל", "תשחית", "כו':", "בשלמא", "בל", "תטמא", "למתים", "דכתיב", "(ויקרא", "כא,", "א)", "אמור", "אל", "הכהנים", "בני", "אהרן", "בני", "אהרן", "ולא", "בנות", "אהרן", "אלא", "בל", "תקיף", "ובל", "תשחית", "מנלן"]
def paragraph3 : List String := ["דכתיב", "(ויקרא", "יט,", "כז)", "לא", "תקיפו", "פאת", "ראשכם", "ולא", "תשחית", "את", "פאת", "זקנך", "כל", "שישנו", "בהשחתה", "ישנו", "בהקפה", "והני", "נשי", "הואיל", "ולא", "איתנהו", "בהשחתה", "ליתנהו", "בהקפה"]
def paragraph4 : List String := ["ומנלן", "דלא", "איתנהו", "בהשחתה", "איבעית", "אימא", "סברא", "דהא", "לא", "אית", "להו", "זקן", "ואיבעית", "אימא", "קרא", "דאמר", "קרא", "לא", "תקיפו", "פאת", "ראשכם", "ולא", "תשחית", "את", "פאת", "זקנך"]
def paragraph5 : List String := ["מדשני", "קרא", "בדיבוריה", "דא\"כ", "ניכתוב", "רחמנא", "פאת", "זקנכם", "מאי", "זקנך", "זקנך", "ולא", "זקן", "אשתך"]
def paragraph6 : List String := ["ולא", "והתניא", "זקן", "אשה", "והסריס", "שהעלו", "שער", "הרי", "הן", "כזקן", "לכל", "דבריהם", "מאי", "לאו", "להשחתה"]
def paragraph8 : List String := ["ואי", "סבירא", "לן", "דכי", "כתב", "בני", "אהרן", "אכוליה", "ענינא", "כתיב", "נישתוק", "קרא", "מיניה", "ותיתי", "בק\"ו", "ואנא", "אמינא", "ומה", "כהנים", "שריבה", "בהם", "הכתוב", "מצות", "יתירות", "בני", "אהרן", "ולא", "בנות", "אהרן", "ישראל", "לא", "כ\"ש"]
def paragraph9 : List String := ["אי", "לאו", "ג\"ש", "הוה", "אמינא", "הפסק", "הענין"]
def paragraph10 : List String := ["השתא", "נמי", "נימא", "הפסיק", "הענין", "ואי", "משום", "ג\"ש", "מיבעי", "ליה", "לכדתניא", "(ויקרא", "כא,", "ה)", "לא", "יגלחו", "יכול", "גילחו", "במספריים", "יהיה", "חייב", "ת\"ל", "(ויקרא", "יט,", "כז)", "לא", "תשחית"]
def paragraph11 : List String := ["יכול", "לקטו", "במלקט", "וברהיטני", "יהא", "חייב", "ת\"ל", "לא", "יגלחו", "הא", "כיצד", "גילוח", "שיש", "בה", "השחתה", "הוי", "אומר", "זה", "תער"]
def paragraph12 : List String := ["א\"כ", "ניכתוב", "קרא", "את", "שבזקנך", "מאי", "פאת", "זקנך", "ש\"מ", "תרתי"]
def paragraph13 : List String := ["ואלא", "הא", "דתניא", "זקן", "האשה", "והסריס", "שהעלו", "שער", "הרי", "הן", "כזקן", "לכל", "דבריהם", "למאי", "הלכתא", "אמר", "מר", "זוטרא", "לטומאת", "נגעים"]
def paragraph14 : List String := ["טומאת", "נגעים", "בהדיא", "כתיבא", "(ויקרא", "יג,", "כט)", "ואיש", "או", "אשה", "כי", "יהיה", "בו", "נגע", "בראש", "או", "בזקן", "אלא", "אמר", "מר", "זוטרא", "לטהרת", "נגעים"]
def paragraph15 : List String := ["טהרת", "נגעים", "נמי", "פשיטא", "כיון", "דבת", "טומאה", "היא", "בת", "טהרה", "היא", "איצטריך", "סד\"א", "לצדדים", "כתיב", "איש", "או", "אשה", "כי", "יהיה", "בו", "נגע", "בראש", "או", "בזקן", "הדר", "אתאן", "לאיש", "קמ\"ל"]
def paragraph16 : List String := ["איסי", "תני", "אף", "בל", "יקרחו", "נשים", "פטורות", "מ\"ט", "דאיסי", "דדריש", "הכי", "(דברים", "יד,", "א)", "בנים", "אתם", "לה'", "אלהיכם", "לא", "תתגודדו", "ולא", "תשימו", "קרחה", "בין", "עיניכם", "למת", "כי", "עם", "קדוש", "אתה", "לה'", "אלהיך", "בנים", "ולא", "בנות", "לקרחה"]
def paragraph17 : List String := ["אתה", "אומר", "לקרחה", "או", "אינו", "אלא", "לגדידה", "כשהוא", "אומר", "כי", "עם", "קדוש", "אתה", "לה'", "אלהיך", "הרי", "גדידה", "אמור", "הא", "מה", "אני", "מקיים", "בנים", "ולא", "בנות", "לקרחה"]
def paragraph18 : List String := ["ומה", "ראית", "לרבות", "את", "הגדידה", "ולהוציא", "את", "הקרחה", "מרבה", "אני", "את", "הגדידה", "שישנה", "במקום", "השער", "ושלא", "במקום", "שער", "ומוציא", "אני", "את", "הקרחה", "שאינה", "אלא", "במקום", "שער"]
def paragraph19 : List String := ["ואימא", "בנים", "ולא", "בנות", "בין", "לקרחה", "בין", "לגדידה", "וכי", "כתב", "כי", "עם", "קדוש", "אתה", "לה'", "אלהיך", "בשריטה", "הוא", "דכתיב", "קסבר", "איסי", "שריטה", "וגדידה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
def context35bp2 : List String := ["חוץ", "מבל", "תקיף", "ובל", "תשחית", "כו':", "בשלמא", "בל", "תטמא", "למתים", "דכתיב", "(ויקרא", "כא,", "א)", "אמור", "אל", "הכהנים", "בני", "אהרן", "בני", "אהרן", "ולא", "בנות", "אהרן", "אלא", "בל", "תקיף", "ובל", "תשחית", "מנלן"]
def context35bp7 : List String := ["אמר", "אביי", "להשחתה", "לא", "מצית", "אמרת", "דיליף", "פאת", "פאת", "מבני", "אהרן", "מה", "להלן", "נשים", "פטורות", "אף", "כאן", "נשים", "פטורות"]
def context35ap10 : List String := ["וצריכא", "דאי", "אשמעינן", "הך", "קמייתא", "משום", "כפרה", "חס", "רחמנא", "עלה", "אבל", "דינין", "אימא", "איש", "דבר", "משא", "ומתן", "אין", "אשה", "לא"]
def context35ap11 : List String := ["ואי", "אשמועינן", "הא", "משום", "דחיותה", "היא", "אבל", "כופר", "אימא"]
def context35bp13 : List String := ["ואלא", "הא", "דתניא", "זקן", "האשה", "והסריס", "שהעלו", "שער", "הרי", "הן", "כזקן", "לכל", "דבריהם", "למאי", "הלכתא", "אמר", "מר", "זוטרא", "לטומאת", "נגעים"]
def context35bp16 : List String := ["איסי", "תני", "אף", "בל", "יקרחו", "נשים", "פטורות", "מ\"ט", "דאיסי", "דדריש", "הכי", "(דברים", "יד,", "א)", "בנים", "אתם", "לה'", "אלהיכם", "לא", "תתגודדו", "ולא", "תשימו", "קרחה", "בין", "עיניכם", "למת", "כי", "עם", "קדוש", "אתה", "לה'", "אלהיך", "בנים", "ולא", "בנות", "לקרחה"]
def context36ap1 : List String := ["אחת", "היא"]
def included (penalties judgments ransom : Bool) := penalties && judgments && ransom
def applies (paired beard : Bool) := paired && beard
def reaches (continuous analogy : Bool) := continuous || analogy
def razorTest (shaves destroys : Bool) := shaves && destroys
def purification (hasLesion separateReading : Bool) := hasLesion && !separateReading
def site (cut hair : Bool) := cut || hair
def reservedForScratching (sameAct : Bool) := !sameAct
def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((context35bp2.drop 19).take 5 = ["בני", "אהרן", "ולא", "בנות", "אהרן"]) else
  if p = «abaye» then decide ((context35bp7.drop 1).take 1 = ["אביי"]) else
  if p = «mar-zutra» then decide ((context35bp13.drop 16).take 2 = ["מר", "זוטרא"]) else
  if p = «issi-on-baldness» then decide ((context35bp16.drop 0).take 2 = ["איסי", "תני"]) else
  false

theorem independentCases (p j : Bool) :
    ((words.drop 0).take 6 = ["איש", "דבר", "מצות", "אין", "אשה", "לא"] ∧
     (words.drop 9).take 4 = ["משום", "דאיכא", "איבוד", "נשמה"] ∧
     (words.drop 21).take 1 = ["צריכא:"]) ∧
    (((context35ap10.drop 10).take 3 = ["אבל", "דינין", "אימא"] ∧ (context35ap11.drop 6).take 3 = ["אבל", "כופר", "אימא"]) ∧ (included p j true = true ↔ p = true ∧ j = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases j <;> decide

theorem linkedRestrictions (b : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 41).take 5 = ["בני", "אהרן", "ולא", "בנות", "אהרן"] ∧
     (words.drop 65).take 5 = ["כל", "שישנו", "בהשחתה", "ישנו", "בהקפה"] ∧
     (words.drop 82).take 3 = ["איבעית", "אימא", "סברא"] ∧
     (words.drop 112).take 6 = ["מאי", "זקנך", "זקנך", "ולא", "זקן", "אשתך"] ∧
     (words.drop 120).take 5 = ["זקן", "אשה", "והסריס", "שהעלו", "שער"]) ∧
    (applies true b = b ∧ applies true false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem scope (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 133).take 10 = ["ואי", "סבירא", "לן", "דכי", "כתב", "בני", "אהרן", "אכוליה", "ענינא", "כתיב"] ∧
     (words.drop 165).take 7 = ["אי", "לאו", "ג\"ש", "הוה", "אמינא", "הפסק", "הענין"]) ∧
    (reaches c true ≠ reaches c false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem razor  :
    ((words.drop 188).take 5 = ["יכול", "גילחו", "במספריים", "יהיה", "חייב"] ∧
     (words.drop 199).take 4 = ["יכול", "לקטו", "במלקט", "וברהיטני"] ∧
     (words.drop 210).take 8 = ["גילוח", "שיש", "בה", "השחתה", "הוי", "אומר", "זה", "תער"] ∧
     (words.drop 223).take 5 = ["מאי", "פאת", "זקנך", "ש\"מ", "תרתי"]) ∧
    (razorTest true false = false ∧ razorTest false true = false ∧ razorTest true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem lesion (s : Bool) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 231).take 5 = ["זקן", "האשה", "והסריס", "שהעלו", "שער"] ∧
     (words.drop 246).take 2 = ["לטומאת", "נגעים"] ∧
     (words.drop 265).take 6 = ["אלא", "אמר", "מר", "זוטרא", "לטהרת", "נגעים"] ∧
     (words.drop 283).take 3 = ["סד\"א", "לצדדים", "כתיב"]) ∧
    (purification true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem sites (h : Bool) :
    (inPassage «issi-on-baldness» = true ∧
     (words.drop 332).take 4 = ["בנים", "ולא", "בנות", "לקרחה"] ∧
     (words.drop 336).take 7 = ["אתה", "אומר", "לקרחה", "או", "אינו", "אלא", "לגדידה"] ∧
     (words.drop 374).take 6 = ["שישנה", "במקום", "השער", "ושלא", "במקום", "שער"]) ∧
    (site true h ≠ site false h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem scratching  :
    (inPassage «issi-on-baldness» = true ∧
     (words.drop 392).take 4 = ["בין", "לקרחה", "בין", "לגדידה"] ∧
     (words.drop 407).take 4 = ["קסבר", "איסי", "שריטה", "וגדידה"]) ∧
    (((context36ap1.drop 0).take 2 = ["אחת", "היא"]) ∧ (reservedForScratching false = true ∧ reservedForScratching true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExemptionsAndBeardRules
