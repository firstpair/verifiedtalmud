import VerifiedTalmud.Catalog
/-! 4a:5–11. The two spellings of refusal, including Balaam’s, supply the contrast. Count descendants through a child as children already. Extending the bar to offspring of impaired lineage changes the result precisely when that offspring is the only remaining witness. Test two candidate explanations for the father’s entitlement, absence of effort and provision of food. They point in opposite directions for the two payments. Contrast the final question about two ages, where Rabba’s ensuing answer makes the phrases clarify one another. -/
namespace Talmud.TheYodAndTwoIndependentEntitlements
open Catalog

def paragraph5 : List String := ["וממאי", "דדרשינן", "הכי", "דתניא", "(ויקרא", "כב,", "יג)", "וזרע", "אין", "לה"]
def paragraph6 : List String := ["אין", "לי", "אלא", "זרעה", "זרע", "זרעה", "מנין", "ת\"ל", "זרע", "אין", "לה", "עיין", "לה", "ואין", "לי", "אלא", "זרע", "כשר", "זרע", "פסול", "מנין", "ת\"ל", "זרע", "אין", "לה", "עיין", "לה"]
def paragraph7 : List String := ["והא", "אפיקתיה", "לזרע", "זרעה", "זרע", "זרעה", "לא", "איצטריך", "קרא", "דבני", "בנים", "הרי", "הן", "כבנים", "כי", "איצטריך", "קרא", "לזרע", "פסול"]
def paragraph8 : List String := ["ותנא", "גופיה", "מנליה", "דדריש", "הכי", "אמרי", "כתיב", "(במדבר", "כב,", "יד)", "מאן", "בלעם", "(דברים", "כה,", "ז)", "ומאן", "יבמי", "דלא", "כתיב", "בהו", "יו\"ד", "והכא", "כתיב", "ביה", "יו\"ד", "ש\"מ", "לדרשא", "הוא", "דאתא"]
def paragraph9 : List String := ["ואיצטריך", "למכתב", "קידושיה", "לאביה", "ואיצטריך", "למכתב", "מעשה", "ידיה", "לאביה", "דאי", "כתב", "רחמנא", "קידושיה", "לאביה", "הוה", "אמינא", "משום", "דלא", "טרחא", "בהו", "אבל", "מעשה", "ידיה", "דקא", "טרחא", "בהו", "אימא", "דידה", "הוו"]
def paragraph10 : List String := ["ואי", "אשמעינן", "מעשה", "ידיה", "דקא", "מתזנא", "מיניה", "אבל", "קידושיה", "דמעלמא", "קאתי", "לה", "אימא", "דידה", "הוו", "צריכא:"]
def paragraph11 : List String := ["גופא", "ויצאה", "חנם", "אלו", "ימי", "בגרות", "אין", "כסף", "אלו", "ימי", "נערות", "ולכתוב", "רחמנא", "נערות", "ולא", "בעי", "בגרות"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context4ap8 : List String := ["ותנא", "גופיה", "מנליה", "דדריש", "הכי", "אמרי", "כתיב", "(במדבר", "כב,", "יד)", "מאן", "בלעם", "(דברים", "כה,", "ז)", "ומאן", "יבמי", "דלא", "כתיב", "בהו", "יו\"ד", "והכא", "כתיב", "ביה", "יו\"ד", "ש\"מ", "לדרשא", "הוא", "דאתא"]
def context4ap12 : List String := ["אמר", "רבה", "בא", "זה", "ולמד", "על", "זה"]
def keepsOut (child grandchild flawed : Bool) :=
  child || grandchild || flawed
def proposed (effort upkeep : Bool) := (!effort, upkeep)
def inPassage (p : Person) : Bool :=
  if p = «balaam» then decide ((context4ap8.drop 10).take 2 = ["מאן", "בלעם"]) else
  if p = «rabbah-b-nachmani» then decide ((context4ap12.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (c g : Bool) :
    (inPassage «balaam» = true ∧
     (words.drop 7).take 3 = ["וזרע", "אין", "לה"] ∧
     (words.drop 28).take 3 = ["זרע", "פסול", "מנין"] ∧
     (words.drop 46).take 5 = ["דבני", "בנים", "הרי", "הן", "כבנים"] ∧
     (words.drop 73).take 4 = ["דלא", "כתיב", "בהו", "יו\"ד"]) ∧
    (keepsOut c g true ≠ keepsOut c g false ↔ c = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 85).take 4 = ["ואיצטריך", "למכתב", "קידושיה", "לאביה"] ∧
     (words.drop 118).take 3 = ["דקא", "מתזנא", "מיניה"] ∧
     (words.drop 141).take 6 = ["ולכתוב", "רחמנא", "נערות", "ולא", "בעי", "בגרות"]) ∧
    (((context4ap12.drop 2).take 5 = ["בא", "זה", "ולמד", "על", "זה"]) ∧ (proposed false false = (true, false) ∧ proposed true true = (false, true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheYodAndTwoIndependentEntitlements
