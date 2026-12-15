import VerifiedTalmud.Catalog
/-! 76b:6–7. Amounts are in quarters of a reviit; the flag says the liquid is wine. Wine is measured by what dilutes a cup, a quarter-reviit; other liquids need a whole reviit. ר״ש in the mishna is taken to be Rabbi Shimon bar Yoḥai. The English of this section is shifted by one paragraph after the chapter-closing line. Rav Naḥman, citing Rabba bar Avuha: the cup of blessing needs a quarter-reviit of wine so that diluted it comes to a reviit; one part wine to three of water. -/
namespace Talmud.QuarterOfARiviitForTheCup
open Catalog

def paragraph6 : List String := ["מתני׳", "המוציא", "יין", "כדי", "מזיגת", "הכוס", "חלב", "כדי", "גמיעה", "דבש", "כדי", "ליתן", "על", "הכתית", "שמן", "כדי", "לסוך", "אבר", "קטן", "מים", "כדי", "לשוף", "בהם", "את", "הקילור", "ושאר", "כל", "המשקין", "ברביעית", "וכל", "השופכין", "ברביעית", "ר\"ש", "אומר", "כולן", "ברביעית", "ולא", "נאמרו", "כל", "השיעורין", "הללו", "אלא", "למצניעיהן:"]
def paragraph7 : List String := ["גמ׳", "תנא", "כדי", "מזיגת", "כוס", "יפה", "ומאי", "כוס", "יפה", "כוס", "של", "ברכה", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "כוס", "של", "ברכה", "צריך", "שיהא", "בו", "רובע", "רביעית", "כדי", "שימזגנו", "ויעמוד", "על", "רביעית"]

def words : List String := paragraph6 ++ paragraph7
abbrev carryLiable (quarters : Nat) (isWine : Bool) : Bool := if isWine then decide (quarters ≥ 1) else decide (quarters ≥ 4)
abbrev mixedCup (wineParts waterParts : Nat) : Nat := wineParts + waterParts

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 32).take 1 = ["ר\"ש"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 56).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 59).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 25).take 4 = ["ושאר", "כל", "המשקין", "ברביעית"]) ∧
    (carryLiable 1 true = true ∧ carryLiable 1 false = false ∧ carryLiable 4 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 62).take 8 = ["כוס", "של", "ברכה", "צריך", "שיהא", "בו", "רובע", "רביעית"]) ∧
    (mixedCup 1 3 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.QuarterOfARiviitForTheCup
