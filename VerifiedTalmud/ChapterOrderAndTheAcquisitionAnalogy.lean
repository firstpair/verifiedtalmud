import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13a:11, 13a:16–17. The question expects inherent sanctity first. The western replies offer either the value recalled in Rabbi Ḥanina’s earlier exchange about help during the Exodus or the brevity of the donkey laws. Either consideration explains the order. Test the inference proposed for the report of Rabbi Yitzḥak bar Naḥmani through Reish Lakish in Rabbi Oshaya’s name. The counterexample accepts money in the first category but requires drawing the goods. Abaye supplies a separate textual basis. -/
namespace Talmud.ChapterOrderAndTheAcquisitionAnalogy
open Catalog

def paragraph11 : List String := ["גמ׳", "מאי", "איריא", "דתני", "עובר", "חמורו", "ברישא", "והדר", "תני", "עובר", "פרתו", "ליתני", "ברישא", "עובר", "פרתו", "דקדושת", "הגוף", "הוא", "והדר", "ליתני", "עובר", "חמורו", "דקדושת", "דמים", "הוא"]
def paragraph16 : List String := ["הקישו", "הכתוב", "לאחוזה", "מה", "אחוזה", "נקנית", "בכסף", "ובשטר", "ובחזקה", "אף", "עבד", "כנעני", "נקנה", "בכסף", "ממונו", "לא", "כל", "שכן", "הוא"]
def paragraph17 : List String := ["אם", "כן", "אפי'", "בשטר", "ובחזקה", "נמי", "ועוד", "ישראל", "מישראל", "יוכיחו", "דגופיה", "קני", "ליה", "בכסף", "ממונו", "במשיכה"]
def context13ap12 : List String := ["אמרי", "במערבא", "איבעית", "אימא", "איידי", "דחביבא", "ליה", "כדרבי", "חנינא", "ואי", "בעית", "אימא", "איידי", "דזוטרן", "מיליה", "דבהמה", "טמאה", "פסיק", "ושדי", "לה"]
def context13ap13 : List String := ["אמר", "ר'", "יצחק", "בר", "נחמני", "אמר", "ריש", "לקיש", "משום", "ר'", "אושעיא", "ישראל", "שנתן", "מעות", "לעובד", "כוכבים", "בבהמתו", "בדיניהם", "אע\"פ", "שלא", "משך", "קנה", "וחייבת", "בבכורה", "ועובד", "כוכבים", "שנתן", "מעות", "לישראל", "בבהמתו", "בדיניהם", "אע\"פ", "שלא", "משך", "קנה", "ופטור", "מן", "הבכורה"]
def context13ap18 : List String := ["אלא", "אמר", "אביי", "בדיניהם", "שפסקה", "להם", "תורה", "(ויקרא", "כה,", "יד)", "או", "קנה", "מיד", "עמיתך", "מיד", "עמיתך", "הוא", "דבמשיכה", "הא", "מיד", "עובד", "כוכבים", "בכסף"]
def context5bp3 : List String := ["אמר", "ר'", "חנינא", "שאלתי", "את", "ר'", "אליעזר", "בבית", "מותבא", "רבא", "מה", "נשתנו", "פטרי", "חמורים", "מפטרי", "סוסים", "וגמלים", "א\"ל", "גזירת", "הכתוב", "היא", "ועוד", "שסייעו", "ישראל", "בשעת", "יציאתם", "ממצרים", "שאין", "לך", "כל", "אחד", "ואחד", "מישראל", "שלא", "היו", "עמו", "תשעים", "חמורים", "לובים", "טעונים", "מכספה", "וזהבה", "של", "מצרים"]
def words : List String := paragraph11 ++ paragraph16 ++ paragraph17

def donkeyFirst (dear brief : Bool) := dear || brief
def extendsToGoods (moneyForPerson goodsByMoney : Bool) := !moneyForPerson || goodsByMoney

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-firstborn-donkey» then decide ((context13ap12.drop 7).take 2 = ["כדרבי", "חנינא"]) else
  if p = «rabbi-yitzhak-b-nahmani» then decide ((context13ap13.drop 2).take 3 = ["יצחק", "בר", "נחמני"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context13ap13.drop 5).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «rabbi-oshaya» then decide ((context13ap13.drop 10).take 1 = ["אושעיא"]) else
  if p = «abaye» then decide ((context13ap18.drop 1).take 2 = ["אמר", "אביי"]) else
  false

theorem orderOfStudy (dear short : Bool) :
    (inPassage «rabbi-hanina-firstborn-donkey» = true ∧
     (context5bp3.drop 22).take 5 = ["שסייעו", "ישראל", "בשעת", "יציאתם", "ממצרים"] ∧
     (context13ap12.drop 13).take 4 = ["דזוטרן", "מיליה", "דבהמה", "טמאה"] ∧
     (words.drop 11).take 7 = ["ליתני", "ברישא", "עובר", "פרתו", "דקדושת", "הגוף", "הוא"] ∧
     (words.drop 20).take 5 = ["עובר", "חמורו", "דקדושת", "דמים", "הוא"]) ∧
    (donkeyFirst dear short = false ↔ dear = false ∧ short = false) := by
  refine ⟨by decide, ?_⟩
  cases dear <;> cases short <;> decide

theorem analogy (first goods : Bool) :
    (inPassage «rabbi-yitzhak-b-nahmani» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 34).take 10 = ["אף", "עבד", "כנעני", "נקנה", "בכסף", "ממונו", "לא", "כל", "שכן", "הוא"] ∧
     (words.drop 54).take 6 = ["דגופיה", "קני", "ליה", "בכסף", "ממונו", "במשיכה"]) ∧
    (extendsToGoods first goods = false ↔ first = true ∧ goods = false) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases goods <;> decide

end Talmud.ChapterOrderAndTheAcquisitionAnalogy
