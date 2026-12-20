import VerifiedTalmud.Catalog
/-! 14b:13–14, 14b:15. In Rav Tavyumei’s report from Abaye, label the uses of the pair of clauses by zero for the six-year contrast, one for excluding the heir and two for the appeal to the master. The heir rule moves between clauses. Fix the other prerequisites. The first tanna excludes self-sale. Rabbi Elazar’s reading allows both, using the ear analogy taught by Rabbi Eliezer for the right side. The two similar names belong to different steps. -/
namespace Talmud.TwoServiceClausesAndTheEar
open Catalog

def paragraph13 : List String := ["ואידך", "ועבדך", "לך", "ולא", "ליורש"]
def paragraph14 : List String := ["ואידך", "ועבדך", "אחרינא", "כתיב", "ואידך", "ההוא", "להרצאת", "אדון", "הוא", "דאתא"]
def paragraph15 : List String := ["מאי", "טעמא", "דתנא", "קמא", "דאמר", "מוכר", "עצמו", "אינו", "נרצע", "מדמיעט", "רחמנא", "גבי", "מכרוהו", "ב\"ד", "(שמות", "כא,", "ו)", "ורצע", "אדניו", "את", "אזנו", "במרצע", "אזנו", "שלו", "ולא", "אזנו", "של", "מוכר", "עצמו"]
def context14bp11 : List String := ["רבי", "אלעזר", "אומר", "זה", "וזה", "אינו", "נמכר", "אלא", "לשש", "זה", "וזה", "נרצע", "וזה", "וזה", "מעניקים", "לו", "וזה", "וזה", "רבו", "מוסר", "לו", "שפחה", "כנענית", "מאי", "לאו", "בהא", "קמיפלגי", "דתנא", "קמא", "לא", "יליף", "שכיר", "שכיר", "ור\"א", "יליף", "שכיר", "שכיר"]
def context14bp12 : List String := ["אמר", "רב", "טביומי", "משמיה", "דאביי", "דכולי", "עלמא", "יליף", "שכיר", "שכיר", "והכא", "בהאי", "קרא", "קמיפלגי", "מאי", "טעמא", "דתנא", "קמא", "דאמר", "מוכר", "עצמו", "נמכר", "לשש", "ויתר", "על", "שש", "מיעט", "רחמנא", "גבי", "מכרוהו", "בית", "דין", "(דברים", "טו,", "יב)", "ועבדך", "שש", "שנים", "זה", "ולא", "מוכר", "עצמו"]
def context15ap1 : List String := ["ואידך", "ההיא", "לגזירה", "שוה", "הוא", "דאתא", "דתניא", "רבי", "אליעזר", "אומר", "מנין", "לרציעה", "שהיא", "באזן", "ימנית", "נאמר", "כאן", "אזן", "ונאמר", "להלן", "(ויקרא", "יד,", "יד)", "אזן", "מה", "להלן", "ימין", "אף", "כאן", "ימין"]
def words : List String := paragraph13 ++ paragraph14 ++ paragraph15

def uses (first : Bool) := if first then (0,1) else (1,2)
def pierced (first soldByCourt : Bool) := !first || soldByCourt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((context14bp11.drop 0).take 2 = ["רבי", "אלעזר"]) else
  if p = «rebbi-tavyome» then decide ((context14bp12.drop 0).take 3 = ["אמר", "רב", "טביומי"]) else
  if p = «abaye» then decide ((context14bp12.drop 3).take 2 = ["משמיה", "דאביי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context15ap1.drop 7).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem twice (f : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rebbi-tavyome» = true ∧
     inPassage «abaye» = true ∧
     (context14bp12.drop 35).take 7 = ["ועבדך", "שש", "שנים", "זה", "ולא", "מוכר", "עצמו"] ∧
     (words.drop 1).take 4 = ["ועבדך", "לך", "ולא", "ליורש"] ∧
     (words.drop 6).take 3 = ["ועבדך", "אחרינא", "כתיב"] ∧
     (words.drop 11).take 4 = ["להרצאת", "אדון", "הוא", "דאתא"]) ∧
    (((uses f).1 = 1 ∨ (uses f).2 = 1) ∧ (uses f).1 ≠ (uses f).2) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem ear (c : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context15ap1.drop 24).take 6 = ["מה", "להלן", "ימין", "אף", "כאן", "ימין"] ∧
     (words.drop 20).take 4 = ["מוכר", "עצמו", "אינו", "נרצע"] ∧
     (words.drop 37).take 7 = ["אזנו", "שלו", "ולא", "אזנו", "של", "מוכר", "עצמו"]) ∧
    (pierced true c ≠ pierced false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoServiceClausesAndTheEar
