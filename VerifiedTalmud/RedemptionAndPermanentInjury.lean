import VerifiedTalmud.Catalog
/-! 24a:3, 24a:5, 24a:6–7. In the challenge to the report of Rabbi Shimon ben Elazar in Rabbi Meir’s name, take the tithe to be the husband’s. Then agency depends on his acquisition of the money, leading to Abaye’s answer. With funds attributed to the husband, the dispute over acquisition of the inherited tithe now controls whether the wife redeems as his agent. The model demands visible permanent injury. The eye excludes a replaceable milk tooth and the tooth removes the possible condition of being present at birth. -/
namespace Talmud.RedemptionAndPermanentInjury
open Catalog

def paragraph3 : List String := ["אלא", "לאו", "כי", "האי", "גוונא", "דאקני", "לה", "אחר", "מנה", "ואמר", "לה", "ע\"מ", "שתפדי", "בו", "את", "המעשר", "ואיפכא", "שמענא", "להו"]
def paragraph5 : List String := ["ורבנן", "לטעמייהו", "דאמרי", "ממון", "הדיוט", "הוא", "וקני", "ליה", "בעל", "הילכך", "שליחותא", "דבעל", "קעבדא:"]
def paragraph6 : List String := ["תנא", "יוצא", "בשן", "ועין", "וראשי", "אברים", "שאינן", "חוזרים", "בשלמא", "שן", "ועין", "כתיבי", "אלא", "ראשי", "אברים", "מנלן", "דומיא", "דשן", "ועין", "מה", "שן", "ועין", "מומין", "שבגלוי", "ואינן", "חוזרין", "אף", "כל", "מומין", "שבגלוי", "ואינן", "חוזרין"]
def paragraph7 : List String := ["ואימא", "ניהוו", "שן", "ועין", "כשני", "כתובים", "הבאים", "כאחד", "וכל", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין", "צריכא", "דאי", "כתב", "רחמנא", "שן", "הוה", "אמינא", "אפילו"]

def words : List String := paragraph3 ++ paragraph5 ++ paragraph6 ++ paragraph7
def context24ap1 : List String := ["אין", "אשה", "פודה", "מעשר", "שני", "בלא", "חומש", "ר\"ש", "בן", "אלעזר", "אומר", "משום", "ר'", "מאיר", "אשה", "פודה", "מעשר", "שני", "בלא", "חומש", "היכי", "דמי", "אילימא", "בזוזי", "דבעל", "ומעשר", "דבעל", "שליחותיה", "דבעל", "קא", "עבדה"]
def context24ap4 : List String := ["אמר", "אביי", "איפוך", "רבא", "אמר", "לעולם", "לא", "תיפוך", "והכא", "במעשר", "דאתא", "מבי", "נשא", "עסקינן", "ור\"מ", "לטעמיה", "דאמר", "מעשר", "ממון", "הקדש", "הוא", "ולא", "קני", "ליה", "בעל"]
def context24bp1 : List String := ["שן", "דחלב", "כתב", "רחמנא", "עין", "ואי", "כתב", "רחמנא", "עין", "ה\"א", "מה", "עין", "שנברא", "עמו", "אף", "כל", "שנברא", "עמו", "אבל", "שן", "לא", "צריכא"]
def agent (money tithe : Bool) := money && tithe
def injury (visible permanent : Bool) := visible && permanent
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((context24ap1.drop 7).take 4 = ["ר\"ש", "בן", "אלעזר", "אומר"]) else
  if p = «rabbi-meir» then decide ((context24ap1.drop 11).take 3 = ["משום", "ר'", "מאיר"]) else
  if p = «rava» then decide ((context24ap4.drop 3).take 5 = ["רבא", "אמר", "לעולם", "לא", "תיפוך"]) else
  if p = «abaye» then decide ((context24ap4.drop 0).take 3 = ["אמר", "אביי", "איפוך"]) else
  false

theorem restrictedGrant (m : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 5 = ["ע\"מ", "שתפדי", "בו", "את", "המעשר"]) ∧
    (agent m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem inherited (acquired : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 6 = ["ממון", "הדיוט", "הוא", "וקני", "ליה", "בעל"]) ∧
    (agent true acquired = acquired) := by
  refine ⟨by decide, ?_⟩
  cases acquired <;> decide

theorem toothAndEye (v : Bool) :
    ((words.drop 54).take 4 = ["מומין", "שבגלוי", "ואינן", "חוזרין"] ∧
     (words.drop 79).take 5 = ["צריכא", "דאי", "כתב", "רחמנא", "שן"]) ∧
    (((context24bp1.drop 0).take 5 = ["שן", "דחלב", "כתב", "רחמנא", "עין"]) ∧ (injury v false = false ∧ injury v true = v)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.RedemptionAndPermanentInjury
