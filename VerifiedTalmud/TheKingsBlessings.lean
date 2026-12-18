import VerifiedTalmud.Catalog
/-! 41a:13–25. The flag says whether the king or the High Priest recites them. He replaces forgiveness with the festivals. -/
namespace Talmud.TheKingsBlessings
open Catalog

def paragraph13 : List String := ["ומברך", "עליה", "שמנה", "ברכות", "כו'", "ת\"ר", "[מברכין]", "על", "התורה", "כדרך", "שמברכין", "בבהכ\"נ", "ועל", "העבודה", "ועל", "ההודאה", "ועל", "מחילת", "עון", "כתיקנן", "על", "המקדש", "בפני", "עצמו", "ועל", "הכהנים", "בפני", "עצמן", "על", "ישראל", "בפני", "עצמן", "ועל", "ירושלים", "בפני", "עצמה"]
def paragraph14 : List String := ["והשאר", "תפלה", "ת\"ר", "השאר", "תפלה", "תחנה", "רנה", "ובקשה", "שעמך", "ישראל", "צריכין", "ליוושע", "וחותם", "בשומע", "תפלה", "מכאן", "ואילך", "כל", "אחד", "ואחד", "מביא", "ספר", "תורה", "מתוך", "ביתו", "וקורא", "בו", "וכל", "כך", "למה", "כדי", "להראות", "חזותו", "לרבים"]
def paragraph15 : List String := ["מתני׳", "פרשת", "המלך", "כיצד", "מוצאי", "יו\"ט", "הראשון", "של", "חג", "בשמיני", "במוצאי", "שביעית", "עושין", "לו", "בימה", "של", "עץ", "בעזרה", "והוא", "יושב", "עליה", "שנאמר", "(דברים", "לא,", "י)", "מקץ", "שבע", "שנים", "במועד", "וגו"]
def paragraph16 : List String := ["חזן", "הכנסת", "נוטל", "ס\"ת", "ונותנה", "לראש", "הכנסת", "וראש", "הכנסת", "נותנה", "לסגן", "והסגן", "נותנה", "לכהן", "גדול", "וכ\"ג", "נותנה", "למלך", "והמלך", "עומד", "ומקבל", "וקורא", "יושב"]
def paragraph17 : List String := ["אגריפס", "המלך", "עמד", "וקבל", "וקרא", "עומד", "ושבחוהו", "חכמים", "וכשהגיע", "(דברים", "יז,", "טו)", "ללא", "תוכל", "לתת", "עליך", "איש", "נכרי", "זלגו", "עיניו", "דמעות", "אמרו", "לו", "אל", "תתירא", "אגריפס", "אחינו", "אתה", "אחינו", "אתה"]
def paragraph18 : List String := ["וקורא", "מתחילת", "(דברים", "א,", "א)", "אלה", "הדברים", "עד", "(דברים", "ו,", "ד)", "שמע", "ושמע", "והיה", "אם", "שמוע", "עשר", "תעשר", "כי", "תכלה", "לעשר", "ופרשת", "המלך", "וברכות", "וקללות", "עד", "שגומר", "כל", "הפרשה"]
def paragraph19 : List String := ["ברכות", "שכהן", "גדול", "מברך", "אותן", "המלך", "מברך", "אותן", "אלא", "שנותן", "של", "רגלים", "תחת", "מחילת", "העון"]
def paragraph20 : List String := ["גמ׳", "בשמיני", "סלקא", "דעתך", "אימא", "בשמינית"]
def paragraph21 : List String := ["וכל", "הני", "למה", "לי"]
def paragraph22 : List String := ["צריכי", "דאי", "כתב", "רחמנא", "מקץ", "הוה", "אמינא", "נימנו", "מהשתא", "ואע\"ג", "דלא", "מתרמי", "בשמיטה", "כתב", "רחמנא", "שמיטה"]
def paragraph23 : List String := ["ואי", "כתב", "רחמנא", "שמיטה", "ה\"א", "בסוף", "שמיטה", "כתב", "רחמנא", "במועד"]
def paragraph24 : List String := ["ואי", "כתב", "במועד", "ה\"א", "מריש", "שתא", "כתב", "רחמנא", "בחג", "הסוכות"]
def paragraph25 : List String := ["ואי", "כתב", "רחמנא", "בחג", "הסוכות", "הוה", "אמינא", "אפי'", "יו\"ט", "אחרון", "כתב", "רחמנא", "בבוא", "כל", "ישראל"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25
abbrev blessings2212 (king : Bool) : List String := ["torah", "service", "thanks", if king then "festivals" else "forgiveness", "temple", "priests", "israel", "jerusalem"]

def inPassage (p : Person) : Bool :=
  if p = «agrippa» then decide ((words.drop 123).take 1 = ["אגריפס"]) else
  false

theorem textualCase  :
    (inPassage «agrippa» = true ∧
     (words.drop 0).take 4 = ["ומברך", "עליה", "שמנה", "ברכות"]) ∧
    ((blessings2212 false).length = 8 ∧ (blessings2212 true).length = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «agrippa» = true ∧
     (words.drop 190).take 7 = ["אלא", "שנותן", "של", "רגלים", "תחת", "מחילת", "העון"]) ∧
    ((blessings2212 true).contains "festivals" = true ∧ (blessings2212 true).contains "forgiveness" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheKingsBlessings
