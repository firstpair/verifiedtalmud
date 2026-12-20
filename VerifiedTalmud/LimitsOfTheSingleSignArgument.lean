import VerifiedTalmud.Catalog
import VerifiedTalmud.HeadMajorityAndOneSign
/-! 7a:4, 7a:9–10, 7a:11. One could have required complete likeness for firstborn status. The middle level from the preceding question separates that stronger proposal from head and majority, even holding the food test fixed. The proposed counterexample agrees with Rabbi Shimon’s prohibition at zero signs yet permits a single sign. This preserves the possibility that the baraita follows him on only one issue. Within Rabbi Yehoshua ben Levi’s premise, the literal cross-category reading is excluded. For the earlier dispute of Rabbi Yehoshua and Rabbi Eliezer, Rabbi Yirmeya proposes an anomalous offspring of a cow within the same stock. This tests the textual categories only. -/
namespace Talmud.LimitsOfTheSingleSignArgument
open Catalog

def paragraph4 : List String := ["לעולם", "אימא", "לך", "לאכילה", "נמי", "בעי", "ובכורה", "איצטריך", "סד\"א", "הואיל", "וכתיב", "(במדבר", "יח,", "יז)", "אך", "בכור", "שור", "עד", "שיהא", "הוא", "שור", "ובכורו", "שור", "ולא", "תיסגי", "ליה", "בראשו", "ורובו", "עד", "דאיכא", "כוליה", "קמשמע", "לן"]
def paragraph9 : List String := ["קרי", "ליה", "טמא", "כרבי", "שמעון", "וקאמר", "אבל", "אתה", "אוכל", "הבא", "בסימן", "אחד"]
def paragraph10 : List String := ["האי", "תנא", "סבר", "ליה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]
def paragraph11 : List String := ["ואיכא", "דמקשי", "ומותיב", "עבורו", "מן", "הטמא", "מי", "מעברא"]
def context7ap2 : List String := ["ת\"ש", "בהמה", "טהורה", "שילדה", "מין", "בהמה", "טמאה", "אסור", "באכילה", "ואם", "דומה", "ראשו", "ורובו", "לאמו", "חייב", "בבכורה", "שמע", "מינה", "לאכילה", "נמי", "בעי", "ר'", "שמעון", "ראשו", "ורובו"]
def context7ap12 : List String := ["והאמר", "ר'", "יהושע", "בן", "לוי", "לעולם", "אין", "מתעברת", "לא", "טמאה", "מן", "הטהור", "ולא", "טהורה", "מן", "הטמא", "ולא", "גסה", "מן", "הדקה", "ולא", "דקה", "מן", "הגסה", "ולא", "בהמה", "מן", "חיה", "ולא", "חיה", "מן", "בהמה"]
def context7ap14 : List String := ["וא\"ר", "ירמיה", "דאיעבר", "מקלוט", "בן", "פרה", "ואליבא", "דרבי", "שמעון", "קאמר", "וקאמר", "אבל", "אתה", "אוכל", "הבא", "בסימן", "אחד"]
def context7ap7 : List String := ["יכול", "אפילו", "עבורו", "מן", "הטמא", "ת\"ל", "(דברים", "יד,", "ד)", "שה", "כשבים", "ושה", "עזים", "עד", "שיהא", "אביו", "כבש", "ואמו", "כבשה", "דברי", "ר'", "יהושע"]
def context7ap8 : List String := ["ר'", "אליעזר", "אומר", "לא", "בא", "הכתוב", "להתיר", "את", "המותר", "אלא", "להוסיף", "על", "המותר", "ואיזה", "זה", "טמא", "הנולד", "מן", "הטהור", "ועבורו", "מן", "הטמא", "או", "אינו", "אלא", "עבורו", "מן", "הטהור", "תלמוד", "לומר", "שור", "שה", "כשבים", "ושה", "עזים", "מכל", "מקום"]
def context7ap5 : List String := ["ת\"ש", "(ויקרא", "יא,", "ד)", "אך", "את", "זה", "לא", "תאכלו", "ממעלי", "הגרה", "וממפריסי", "הפרסה", "זה", "אי", "אתה", "אוכל", "אבל", "אתה", "אוכל", "הבא", "בסימן", "אחד"]
def words : List String := paragraph4 ++ paragraph9 ++ paragraph10 ++ paragraph11

open HeadMajorityAndOneSign
def completeOnly (d : Degree) := decide (d = .entire)
def coherent (literalForeign sameStock : Bool) := !literalForeign && sameStock

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context7ap2.drop 22).take 1 = ["שמעון"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((context7ap12.drop 2).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-yirmeyah» then decide ((context7ap14.drop 1).take 1 = ["ירמיה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context7ap7.drop 21).take 1 = ["יהושע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context7ap8.drop 1).take 1 = ["אליעזר"]) else
  false

theorem full (d : Degree) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 10 = ["ולא", "תיסגי", "ליה", "בראשו", "ורובו", "עד", "דאיכא", "כוליה", "קמשמע", "לן"]) ∧
    (strong d ≠ completeOnly d ↔ d = .majorityWithHead) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem partialAgreement :
    (inPassage «shimon-bar-yochai» = true ∧
     (context7ap5.drop 17).take 6 = ["אבל", "אתה", "אוכל", "הבא", "בסימן", "אחד"] ∧
     (words.drop 33).take 5 = ["קרי", "ליה", "טמא", "כרבי", "שמעון"] ∧
     (words.drop 47).take 7 = ["סבר", "ליה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]) ∧
    (strong .none = oneSign .none ∧ oneSign .single = true ∧ strong .single = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem terminology (stock : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context7ap14.drop 2).take 4 = ["דאיעבר", "מקלוט", "בן", "פרה"] ∧
     (words.drop 57).take 5 = ["עבורו", "מן", "הטמא", "מי", "מעברא"]) ∧
    (coherent false stock ≠ coherent true stock ↔ stock = true) := by
  refine ⟨by decide, ?_⟩
  cases stock <;> decide

end Talmud.LimitsOfTheSingleSignArgument
