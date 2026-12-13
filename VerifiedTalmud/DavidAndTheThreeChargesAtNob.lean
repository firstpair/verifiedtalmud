import VerifiedTalmud.Catalog
/-! 95a:6–7. In the account transmitted by Rav Yehudah, search the whole passage for the second word of the first charge. Its three occurrences align exactly with the three separate charges, although the initial conjunction differs. The second option and David’s chosen outcome share their closing two words. They occur in the question and again in the first clause of his reply, before its final negation. -/
namespace Talmud.DavidAndTheThreeChargesAtNob
open Catalog

def paragraph6 : List String := ["(שמואל", "ב", "כא,", "טז)", "וישבי", "בנוב", "אשר", "בילידי", "הרפה", "ומשקל", "קינו", "שלש", "מאות", "משקל", "נחשת", "והוא", "חגור", "חדשה", "ויאמר", "להכות", "את", "דוד", "מאי", "וישבי", "בנוב", "אמר", "רב", "יהודה", "אמר", "רב", "איש", "שבא", "על", "עסקי", "נוב", "א\"ל", "הקב\"ה", "לדוד", "עד", "מתי", "יהיה", "עון", "זה", "טמון", "בידך", "על", "ידך", "נהרגה", "נוב", "עיר", "הכהנים", "ועל", "ידך", "נטרד", "דואג", "האדומי", "ועל", "ידך", "נהרגו", "שאול", "ושלשת", "בניו"]
def paragraph7 : List String := ["רצונך", "יכלו", "זרעך", "או", "תמסר", "ביד", "אויב", "אמר", "לפניו", "רבונו", "של", "עולם", "מוטב", "אמסר", "ביד", "אויב", "ולא", "יכלה", "זרעי"]

def words : List String := paragraph6 ++ paragraph7
def charges := [45, 51, 56]
def suffixes := (List.range words.length).filter fun i => words[i]? == words[46]?

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 21).take 1 = ["דוד"]) else
  if p = «doeg» then decide ((words.drop 54).take 2 = ["דואג", "האדומי"]) else
  if p = «king-saul» then decide ((words.drop 59).take 1 = ["שאול"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 26).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 28).take 3 = ["אמר", "רב", "איש"]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     inPassage «doeg» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 45).take 4 = ["על", "ידך", "נהרגה", "נוב"] ∧
     (words.drop 51).take 4 = ["ועל", "ידך", "נטרד", "דואג"] ∧
     (words.drop 56).take 4 = ["ועל", "ידך", "נהרגו", "שאול"]) ∧
    (suffixes = charges.map (· + 1) ∧ suffixes.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     inPassage «doeg» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 62).take 7 = ["רצונך", "יכלו", "זרעך", "או", "תמסר", "ביד", "אויב"] ∧
     (words.drop 74).take 7 = ["מוטב", "אמסר", "ביד", "אויב", "ולא", "יכלה", "זרעי"]) ∧
    (((List.range words.length).filter fun i => (words.drop i).take 2 == (words.drop 67).take 2) = [67,76]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DavidAndTheThreeChargesAtNob
