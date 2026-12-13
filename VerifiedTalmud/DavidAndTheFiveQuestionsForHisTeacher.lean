import VerifiedTalmud.Catalog
/-! 4a:9–10. Search both paragraphs for the adverb introducing the questions. Its occurrences are precisely one position before each of the five verbs, with no additional occurrence elsewhere in the report or proof text. Each question takes two words. The last ends immediately before David’s closing remark. The verse about speaking before kings follows it and uses a different verb form after the same negative. -/
namespace Talmud.DavidAndTheFiveQuestionsForHisTeacher
open Catalog

def paragraph9 : List String := ["ואידך", "כך", "אמר", "דוד", "לפני", "הקב\"ה", "רבונו", "של", "עולם", "לא", "חסיד", "אני", "שכל", "מלכי", "מזרח", "ומערב", "יושבים", "אגודות", "אגודות", "בכבודם", "ואני", "ידי", "מלוכלכות", "בדם", "ובשפיר", "ובשליא", "כדי", "לטהר", "אשה", "לבעלה", "ולא", "עוד", "אלא", "כל", "מה", "שאני", "עושה", "אני", "נמלך", "במפיבשת", "רבי", "ואומר", "לו", "מפיבשת", "רבי", "יפה", "דנתי", "יפה", "חייבתי", "יפה", "זכיתי", "יפה", "טהרתי", "יפה", "טמאתי", "ולא", "בושתי"]
def paragraph10 : List String := ["א\"ר", "יהושע", "בריה", "דרב", "אידי", "מאי", "קרא", "(תהלים", "קיט,", "מו)", "ואדברה", "בעדותיך", "נגד", "מלכים", "ולא", "אבוש"]

def words : List String := paragraph9 ++ paragraph10
def requests := (List.range words.length).filter fun i => words[i]? == words[45]?
def decisions := [46, 48, 50, 52, 54]

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 3).take 1 = ["דוד"]) else
  if p = «mefiboshet» then decide ((words.drop 39).take 2 = ["במפיבשת", "רבי"]) else
  if p = «rabbi-yehoshua-b-idi» then decide ((words.drop 58).take 4 = ["יהושע", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     inPassage «mefiboshet» = true ∧
     inPassage «rabbi-yehoshua-b-idi» = true ∧
     (words.drop 37).take 4 = ["אני", "נמלך", "במפיבשת", "רבי"] ∧
     (words.drop 45).take 10 = ["יפה", "דנתי", "יפה", "חייבתי", "יפה", "זכיתי", "יפה", "טהרתי", "יפה", "טמאתי"]) ∧
    (requests.map (· + 1) = decisions ∧ decisions.length = 5 ∧ decisions.Pairwise (· < ·)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     inPassage «mefiboshet» = true ∧
     inPassage «rabbi-yehoshua-b-idi» = true ∧
     (words.drop 55).take 2 = ["ולא", "בושתי"] ∧
     (words.drop 67).take 6 = ["ואדברה", "בעדותיך", "נגד", "מלכים", "ולא", "אבוש"]) ∧
    (decisions.getLast? = some (55-1) ∧ (words.drop 55).take 1 = (words.drop 71).take 1 ∧ words[56]? ≠ words[72]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DavidAndTheFiveQuestionsForHisTeacher
