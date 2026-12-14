import VerifiedTalmud.Catalog
/-! 111a:9–10. The model records only the two patriarchs of these paragraphs. The addressee, who is contrasted with them, is not named here. Take one hundred as ten tens of the same coin. -/
namespace Talmud.PatriarchsDidNotQuestion
open Catalog

def paragraph9 : List String := ["אמרתי", "ליצחק", "(בראשית", "כו,", "ג)", "גור", "בארץ", "הזאת", "ואהיה", "עמך", "ואברכך", "בקשו", "עבדיו", "מים", "לשתות", "ולא", "מצאו", "עד", "שעשו", "מריבה", "שנאמר", "(בראשית", "כו,", "כ)", "ויריבו", "רועי", "גרר", "עם", "רועי", "יצחק", "לאמר", "לנו", "המים", "ולא", "הרהר", "אחר", "מדותי"]
def paragraph10 : List String := ["אמרתי", "ליעקב", "(בראשית", "כח,", "יג)", "הארץ", "אשר", "אתה", "שוכב", "עליה", "לך", "אתננה", "ביקש", "מקום", "לנטוע", "אהלו", "ולא", "מצא", "עד", "שקנה", "במאה", "קשיטה", "ולא", "הרהר", "אחר", "מדותי", "ולא", "אמרו", "לי", "מה", "שמך", "ואתה", "אמרת", "לי", "מה", "שמך", "בתחלה", "ועכשיו", "אתה", "אומר", "לי", "(שמות", "ה,", "כג)", "והצל", "לא", "הצלת", "את", "עמך", "(שמות", "ו,", "א)", "עתה", "תראה", "(את)", "אשר", "אעשה", "לפרעה", "במלחמת", "פרעה", "אתה", "רואה", "ואי", "אתה", "רואה", "במלחמת", "שלשים", "ואחד", "מלכים"]

def words : List String := paragraph9 ++ paragraph10
abbrev questioned (p : Person) : Bool := decide (p ≠ «isaac» ∧ p ≠ «jacob»)

def inPassage (p : Person) : Bool :=
  if p = «isaac» then decide ((words.drop 1).take 1 = ["ליצחק"]) else
  if p = «jacob» then decide ((words.drop 38).take 1 = ["ליעקב"]) else
  if p = «pharaoh» then decide ((words.drop 94).take 1 = ["לפרעה"]) else
  false

theorem textualCase  :
    (inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «pharaoh» = true ∧
     (words.drop 33).take 4 = ["ולא", "הרהר", "אחר", "מדותי"]) ∧
    (questioned «isaac» = false ∧ questioned «jacob» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Nat) :
    (inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «pharaoh» = true ∧
     (words.drop 57).take 2 = ["במאה", "קשיטה"]) ∧
    (k = 100 → k = 10 * 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PatriarchsDidNotQuestion
