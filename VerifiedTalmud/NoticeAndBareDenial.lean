import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 37a:6–7, 37a:13, 37a:14, 37a:15. Take the teaching to concern someone not warned. The sacrifice then fits either rule proposed for a warned offender. In Rabba’s reading the full amount can be conceded while the identity of the lenders is disputed. Admitting one actual half instead would leave an equal unpaid half in dispute. Deliberateness can describe the swearer’s own knowledge. That alone does not entail the stronger combination with witnesses. If the second set is competent their evidence could suffice. Ravina’s next-page reply considers a relationship that currently bars them despite an expected future change. -/
namespace Talmud.NoticeAndBareDenial
open Catalog

def paragraph6 : List String := ["וליגמר", "מינה", "דלמא", "דלא", "אתרו", "ביה"]
def paragraph7 : List String := ["ל\"א", "ת\"ש", "אין", "חייבין", "על", "שגגתה", "מה", "הן", "חייבין", "על", "זדונה", "אשם", "בכסף", "שקלים", "מאי", "לאו", "בדאתרו", "ביה", "ה\"נ", "דלא", "אתרו", "ביה"]
def paragraph13 : List String := ["ממאי", "מדקתני", "וכחש", "בה", "פרט", "למודה", "לאחד", "מן", "האחין", "או", "לאחד", "מן", "השותפין", "האי", "לאחד", "מן", "האחין", "ה\"ד", "אילימא", "דאודי", "ליה", "בפלגא", "דידיה", "הא", "איכא", "כפירה", "דאידך", "אלא", "לאו", "דאמרי", "ליה", "מתרוינן", "יזפת", "ואמר", "להו", "לא", "מחד", "מינייכו", "יזפי", "דהויא", "ליה", "כפירת", "דברים", "בעלמא", "ומדרישא", "כפירת", "דברים", "סיפא", "נמי", "כפירת", "דברים"]
def paragraph14 : List String := ["(סימן", "חובה", "כיתות", "דבעל", "הבית", "חומר", "נזירא)", "ת\"ש", "אינו", "חייב", "על", "שגגתה", "ומהו", "חייב", "על", "זדונה", "אשם", "בכסף", "שקלים", "מאי", "לאו", "זדון", "עדים", "לא", "זדון", "עצמו"]
def paragraph15 : List String := ["ת\"ש", "היו", "שתי", "כתי", "עדים", "כפרה", "הראשונה", "ואחר", "כך", "כפרה", "השניה", "שתיהן", "חייבות", "מפני", "שיכולה", "עדות", "להתקיים", "בשתיהן", "בשלמא", "שניה", "תחייב", "דהא", "כפרה", "לה", "כת", "ראשונה", "אלא", "ראשונה", "אמאי", "מיחייבא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph13 ++ paragraph14 ++ paragraph15
def context37ap5 : List String := ["אמר", "להו", "רב", "כהנא", "בר", "מינה", "דההיא", "דאנא", "תנינא", "לה", "והכי", "תנינא", "לה", "אחד", "זדונה", "ואחד", "שגגתה", "אשם", "בכסף", "שקלים", "ומאי", "חומרא", "דאילו", "התם", "חטאת", "בת", "דנקא", "והכא", "אשם", "בכסף", "שקלים"]
def context37ap11 : List String := ["א\"ל", "רב", "חנינא", "לרבה", "תניא", "דמסייע", "לך", "(ויקרא", "ה,", "כב)", "וכחש", "בה", "פרט", "למודה", "לאחד", "מן", "האחין", "או", "לאחד", "מן", "השותפין", "(ויקרא", "ה,", "כב)", "ונשבע", "על", "שקר", "פרט", "ללוה", "בשטר", "וללוה", "בעדים"]
def context37bp1 : List String := ["הא", "קיימא", "שניה"]
def context37bp2 : List String := ["אמר", "רבינא", "הכא", "במאי", "עסקינן", "כגון", "שהיתה", "שניה", "בשעת", "כפירת", "הראשונה", "קרובין", "בנשותיהן", "ונשותיהן", "גוססות", "מהו", "דתימא", "רוב", "גוססין", "למיתה", "קמ\"ל", "השתא", "מיהת", "חיי", "נינהו", "ולא", "שכיבי"]
def consistent (warning sacrificeIfWarned : Bool) := !warning || sacrificeIfWarned
def denied (owed admitted : Nat) := owed - admitted
def sufficient (intent witnesses : Bool) := intent && witnesses
def costly (otherCanTestify : Bool) := !otherCanTestify
def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context37ap5.drop 0).take 4 = ["אמר", "להו", "רב", "כהנא"]) else
  if p = «rav-hanina-deposit-oath» then decide ((context37ap11.drop 1).take 2 = ["רב", "חנינא"]) else
  if p = «rabbah-b-nachmani» then decide ((context37ap11.drop 3).take 1 = ["לרבה"]) else
  if p = «ravina-(i)» then decide ((context37bp2.drop 0).take 2 = ["אמר", "רבינא"]) else
  false

theorem warning (rule : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 2).take 4 = ["דלמא", "דלא", "אתרו", "ביה"] ∧
     (words.drop 24).take 4 = ["ה\"נ", "דלא", "אתרו", "ביה"]) ∧
    (consistent false rule = true) := by
  refine ⟨by decide, ?_⟩
  cases rule <;> decide

theorem identityOfLender (x : Nat) :
    (inPassage «rav-hanina-deposit-oath» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 63).take 4 = ["לא", "מחד", "מינייכו", "יזפי"]) ∧
    (denied (x+x) (x+x) = 0 ∧ denied (x+x) x = x) := by
  refine ⟨by decide, ?_⟩
  simp [denied]

theorem ownKnowledge  :
    ((words.drop 102).take 3 = ["לא", "זדון", "עצמו"]) ∧
    (sufficient true false ≠ sufficient true true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem twoPairs (usable : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 110).take 6 = ["כפרה", "הראשונה", "ואחר", "כך", "כפרה", "השניה"]) ∧
    (((context37bp1.drop 0).take 3 = ["הא", "קיימא", "שניה"] ∧ (context37bp2.drop 11).take 2 = ["קרובין", "בנשותיהן"]) ∧ (costly usable = true ↔ usable = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases usable <;> decide

end Talmud.NoticeAndBareDenial
