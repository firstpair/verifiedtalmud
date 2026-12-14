import VerifiedTalmud.Catalog
/-! 111a:7–8. The model marks only the person whose complaint the paragraph quotes. The rebuke contrasts Moses with the patriarchs. The price given is four hundred silver shekels. -/
namespace Talmud.MosesQuestionedAbrahamDidNot
open Catalog

def paragraph7 : List String := ["תניא", "אמר", "ר'", "אלעזר", "ברבי", "יוסי", "פעם", "אחת", "נכנסתי", "לאלכסנדריא", "של", "מצרים", "מצאתי", "זקן", "אחד", "ואמר", "לי", "בא", "ואראך", "מה", "עשו", "אבותי", "לאבותיך", "מהם", "טבעו", "בים", "מהם", "הרגו", "בחרב", "מהם", "מעכו", "בבנין", "ועל", "דבר", "זה", "נענש", "משה", "רבינו", "שנא'", "(שמות", "ה,", "כג)", "ומאז", "באתי", "אל", "פרעה", "לדבר", "בשמך", "הרע", "לעם", "הזה"]
def paragraph8 : List String := ["אמר", "לו", "הקב\"ה", "חבל", "על", "דאבדין", "ולא", "משתכחין", "הרי", "כמה", "פעמים", "נגליתי", "על", "אברהם", "יצחק", "ויעקב", "באל", "שדי", "ולא", "הרהרו", "על", "מדותי", "ולא", "אמרו", "לי", "מה", "שמך", "אמרתי", "לאברהם", "(בראשית", "יג,", "יז)", "קום", "התהלך", "בארץ", "לארכה", "ולרחבה", "כי", "לך", "אתננה", "בקש", "מקום", "לקבור", "את", "שרה", "ולא", "מצא", "עד", "שקנה", "בד'", "מאות", "שקל", "כסף", "ולא", "הרהר", "על", "מדותי"]

def words : List String := paragraph7 ++ paragraph8
abbrev questioned (p : Person) : Bool := decide (p = «moses»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 3).take 3 = ["אלעזר", "ברבי", "יוסי"]) else
  if p = «moses» then decide ((words.drop 36).take 1 = ["משה"]) else
  if p = «abraham» then decide ((words.drop 64).take 1 = ["אברהם"]) else
  if p = «sarah» then decide ((words.drop 95).take 1 = ["שרה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «moses» = true ∧
     inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 32).take 6 = ["ועל", "דבר", "זה", "נענש", "משה", "רבינו"]) ∧
    (questioned «moses» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «moses» = true ∧
     inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 91).take 7 = ["בקש", "מקום", "לקבור", "את", "שרה", "ולא", "מצא"] ∧
     (words.drop 104).take 4 = ["ולא", "הרהר", "על", "מדותי"]) ∧
    (questioned «abraham» = false ∧ questioned «moses» ≠ questioned «abraham») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MosesQuestionedAbrahamDidNot
