import VerifiedTalmud.Catalog
/-! 54b:20–21, 54b:22. Model Rabban Gamliel’s royal comparison as a counterexample. If action is directed at the living, an inanimate building escapes even if targeted, without positing power in it. The next counterexample concerns the sun, moon, stars and natural features that the world needs. Under the response’s hypothetical rule, worship alone does not determine removal. -/
namespace Talmud.TheSparedBuilding
open Catalog

def paragraph20 : List String := ["אמר", "לו", "כלב", "אתה", "קורא", "אותה", "והלא", "יש", "בה", "ממש", "אמר", "לו", "ומה", "ראית", "אמר", "לו", "פעם", "אחת", "נפלה", "דליקה", "בעירנו", "ונשרפה", "כל", "העיר", "כולה", "ואותו", "בית", "עבודת", "כוכבים", "לא", "נשרף"]
def paragraph21 : List String := ["אמר", "לו", "אמשול", "לך", "משל", "למה\"ד", "למלך", "ב\"ו", "שסרחה", "עליו", "מדינה", "כשהוא", "עושה", "מלחמה", "עם", "החיים", "הוא", "עושה", "או", "עם", "המתים", "הוא", "עושה", "הוי", "אומר", "עם", "החיים", "הוא", "עושה"]
def paragraph22 : List String := ["א\"ל", "כלב", "אתה", "קורא", "אותה", "מת", "אתה", "קורא", "אותה", "א\"כ", "יאבדנה", "מן", "העולם", "אמר", "לו", "אילו", "לדבר", "שאין", "העולם", "צריך", "לו", "היו", "עובדין", "הרי", "הוא", "מבטלה", "הרי", "הן", "עובדין", "לחמה", "וללבנה", "לכוכבים", "ולמזלות", "לאפיקים", "ולגאיות", "יאבד", "עולמו", "מפני", "שוטים", "וכן", "הוא", "אומר"]
def context54bp18 : List String := ["שאל", "פלוספוס", "אחד", "את", "ר\"ג", "כתוב", "בתורתכם", "(דברים", "ד,", "כד)", "כי", "ה'", "אלהיך", "אש", "אוכלה", "הוא", "אל", "קנא", "מפני", "מה", "מתקנא", "בעובדיה", "ואין", "מתקנא", "בה"]
def context55ap1 : List String := ["(צפניה", "א,", "ב)", "אסוף", "אסף", "כל", "מעל", "פני", "האדמה", "נאם", "ה'", "אסף", "אדם", "ובהמה", "אסף", "עוף", "השמים", "ודגי", "הים", "והמכשלות", "את", "הרשעים", "[וגו']", "וכי", "מפני", "שהרשעים", "נכשלים", "בהן", "יאבדם", "מן", "העולם", "והלא", "לאדם", "הן", "עובדין", "(צפניה", "א,", "ג)", "והכרתי", "את", "האדם", "מעל", "פני", "האדמה", "[וגו']"]
def words : List String := paragraph20 ++ paragraph21 ++ paragraph22

def struck (targeted living : Bool) := targeted && living
def spared (worshipped needed : Bool) := !worshipped || needed

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((context54bp18.drop 3).take 2 = ["את", "ר\"ג"]) else
  false

theorem countermodel (aimed : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 25).take 6 = ["ואותו", "בית", "עבודת", "כוכבים", "לא", "נשרף"] ∧
     (words.drop 45).take 7 = ["עם", "החיים", "הוא", "עושה", "או", "עם", "המתים"]) ∧
    (struck aimed false = false ∧ struck true true = true) := by
  refine ⟨by decide, ?_⟩
  cases aimed <;> decide

theorem necessary (necessary : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (context55ap1.drop 23).take 8 = ["וכי", "מפני", "שהרשעים", "נכשלים", "בהן", "יאבדם", "מן", "העולם"] ∧
     (words.drop 75).take 8 = ["אילו", "לדבר", "שאין", "העולם", "צריך", "לו", "היו", "עובדין"] ∧
     (words.drop 95).take 4 = ["יאבד", "עולמו", "מפני", "שוטים"]) ∧
    (spared true necessary = necessary ∧ spared false necessary = true) := by
  refine ⟨by decide, ?_⟩
  cases necessary <;> decide

end Talmud.TheSparedBuilding
