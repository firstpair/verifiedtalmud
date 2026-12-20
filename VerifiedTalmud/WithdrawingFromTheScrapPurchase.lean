import VerifiedTalmud.Catalog
/-! 13b:4–5, 13b:6, 13b:7–8, 13b:14. On the suggested reading of Ameimar with Reish Lakish, the method is shared. The phrases can instead restrict the stated overcharge remedy by counterparty and consecrated status separately. This describes a proposed interpretation of the text. In the alternative argument the text returns to Rabbi Yoḥanan’s account of money as the Torah basis. Hold fixed Ameimar’s use of drawing in the other transaction and test when the two methods differ. Test only which act completes acquisition under the two readings. Before applying Abaye’s mistaken-purchase proposal and Rava’s challenge, the money and drawing tests differ precisely while only one act has occurred. After Rav Ashi’s reading, Ravina takes withdrawal in the first clause as verbal. With no acquisition on either test, the passage separately asks about censure for a broken undertaking under its stated reliance assumption. -/
namespace Talmud.WithdrawingFromTheScrapPurchase
open Catalog

def paragraph4 : List String := ["אמרי", "לעמיתך", "אתה", "מחזיר", "אונאה", "ואי", "אתה", "מחזיר", "אונאה", "לכנעני", "לכנעני", "(ויקרא", "כה", "יד)", "מאל", "תונו", "איש", "את", "אחיו", "נפקא"]
def paragraph5 : List String := ["חד", "בכנעני", "וחד", "בהקדש", "וצריכי", "דאי", "כתב", "רחמנא", "חד", "הוה", "אמינא", "לכנעני", "הוא", "דאין", "לו", "אונאה", "אבל", "הקדש", "יש", "לו", "אונאה", "קמ\"ל"]
def paragraph6 : List String := ["הניחא", "למ\"ד", "גזילו", "אסור", "היינו", "דאצטריך", "קרא", "למישרי", "אונאה", "אלא", "אי", "סבר", "לה", "כמ\"ד", "גזילו", "של", "כנעני", "מותר", "אונאה", "מיבעיא", "אמרי", "אי", "סבר", "לה", "כמ\"ד", "גזילו", "מותר", "על", "כורחיך", "כר'", "יוחנן", "ס\"ל"]
def paragraph7 : List String := ["מיתיבי", "הלוקח", "גרוטאות", "מן", "העובד", "כוכבים", "ומצא", "בהן", "עבודת", "כוכבים", "אם", "עד", "שלא", "נתן", "מעות", "משך", "יחזיר", "ואם", "משנתן", "מעות", "משך", "יוליך", "הנאה", "לים", "המלח"]
def paragraph8 : List String := ["ואי", "אמרת", "מעות", "קונות", "משיכה", "ל\"ל", "הכא", "במאי", "עסקינן", "שקיבל", "עליו", "לדון", "בדיני", "ישראל", "אי", "הכי", "מעות", "למה", "לי", "הכי", "קאמר", "אע\"פ", "שנתן", "מעות", "אי", "משיך", "אין", "ואי", "לא", "לא"]
def paragraph14 : List String := ["קסבר", "דברים", "יש", "בהם", "משום", "מחוסרי", "אמנה", "והני", "מילי", "ישראל", "מישראל", "דקיימו", "בדבורייהו", "אבל", "ישראל", "מעובד", "כוכבים", "דאינהו", "לא", "קיימי", "בדבורייהו", "לא:"]
def context13bp2 : List String := ["אמרי", "ולאמימר", "דאמר", "משיכה", "בעובד", "כוכבים", "קונה", "הניחא", "אי", "סבר", "לה", "כר'", "יוחנן", "דאמר", "דבר", "תורה", "מעות", "קונות", "משיכה", "לא", "אהני", "לעמיתך", "לעמיתך", "בכסף", "לעובד", "כוכבים", "במשיכה"]
def context13bp3 : List String := ["אלא", "אי", "סבר", "לה", "כר\"ל", "דאמר", "משיכה", "מפורשת", "מן", "התורה", "לעמיתך", "במשיכה", "ולעובד", "כוכבים", "במשיכה", "לעמיתך", "למה", "לי"]
def context13bp9 : List String := ["אי", "הכי", "קשיא", "רישא", "אמר", "אביי", "רישא", "משום", "דאיכא", "מקח", "טעות", "אמר", "ליה", "רבא", "רישא", "משום", "דאיכא", "מקח", "טעות", "סיפא", "ליכא", "מקח", "טעות"]
def context13bp12 : List String := ["רב", "אשי", "אמר", "מדרישא", "משיכה", "אינה", "קונה", "סיפא", "נמי", "משיכה", "אינה", "קונה", "ואיידי", "דתנא", "רישא", "משך", "תנא", "סיפא", "נמי", "משך"]
def context13bp13 : List String := ["רבינא", "אמר", "מדסיפא", "משיכה", "קונה", "רישא", "נמי", "משיכה", "קונה", "ורישא", "הכי", "קאמר", "אם", "לא", "נתן", "ולא", "משך", "יחזור", "מאי", "יחזור", "יחזור", "בדברים"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph14

def restitution (excludedParty dedicated : Bool) := !excludedParty && !dedicated
def methodDiff (moneyDomestic pullingOutside : Bool) := moneyDomestic == pullingOutside
def owns (byPull paid drawn : Bool) := if byPull then drawn else paid
def censure (reliance paid drawn : Bool) := reliance && !paid && !drawn

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((context13bp2.drop 1).take 1 = ["ולאמימר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context13bp3.drop 4).take 1 = ["כר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 72).take 1 = ["יוחנן"]) else
  if p = «abaye» then decide ((context13bp9.drop 4).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context13bp9.drop 13).take 1 = ["רבא"]) else
  if p = «rav-ashi» then decide ((context13bp12.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «ravina-(i)» then decide ((context13bp13.drop 0).take 2 = ["רבינא", "אמר"]) else
  false

theorem twoExpressions (p d : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 4 = ["לעמיתך", "אתה", "מחזיר", "אונאה"] ∧
     (words.drop 20).take 4 = ["חד", "בכנעני", "וחד", "בהקדש"]) ∧
    (restitution p d = false ↔ p = true ∨ d = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

theorem alternative (money : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 69).take 5 = ["על", "כורחיך", "כר'", "יוחנן", "ס\"ל"]) ∧
    (methodDiff money true = true ↔ money = true) := by
  refine ⟨by decide, ?_⟩
  cases money <;> decide

theorem mixedOrder (paid drawn : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 84).take 7 = ["אם", "עד", "שלא", "נתן", "מעות", "משך", "יחזיר"] ∧
     (words.drop 120).take 9 = ["אע\"פ", "שנתן", "מעות", "אי", "משיך", "אין", "ואי", "לא", "לא"]) ∧
    (owns true paid drawn ≠ owns false paid drawn ↔ paid ≠ drawn) := by
  refine ⟨by decide, ?_⟩
  cases paid <;> cases drawn <;> decide

theorem wordAlone (byPull relied : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (context13bp13.drop 12).take 6 = ["אם", "לא", "נתן", "ולא", "משך", "יחזור"] ∧
     (words.drop 130).take 6 = ["דברים", "יש", "בהם", "משום", "מחוסרי", "אמנה"] ∧
     (words.drop 140).take 2 = ["דקיימו", "בדבורייהו"]) ∧
    (owns byPull false false = false ∧ censure relied false false = relied) := by
  refine ⟨by decide, ?_⟩
  cases byPull <;> cases relied <;> decide

end Talmud.WithdrawingFromTheScrapPurchase
