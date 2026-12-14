import VerifiedTalmud.Catalog
/-! 23b:8–10. The venom stands between its teeth, so the one who brought it is executed by the sword and the snake is exempt; the first flag marks that view. The snake spews venom by itself, so the snake is stoned and the bringer is exempt; the second flag marks stoning. -/
namespace Talmud.SnakeVenomAndTheOneWhoBrought
open Catalog

def paragraph8 : List String := ["ת\"ש", "השיך", "בו", "את", "הנחש", "רבי", "יהודה", "מחייב", "וחכמים", "פוטרים"]
def paragraph9 : List String := ["ואמר", "רב", "אחא", "בר", "יעקב", "כשתימצי", "לומר", "לדברי", "ר'", "יהודה", "ארס", "נחש", "בין", "שיניו", "הוא", "עומד", "לפיכך", "מכיש", "בסייף", "ונחש", "פטור", "לדברי", "חכמים", "ארס", "נחש", "מעצמו", "מקיא", "לפיכך", "נחש", "בסקילה", "ומכיש", "פטור"]
def paragraph10 : List String := ["ואי", "אמרת", "פי", "פרה", "כחצר", "המזיק", "דמי", "לימא", "ליה", "מאי", "בעי", "ידך", "בפומא", "דחיוואי", "לענין", "קטלא", "לא", "אמרינן"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev bringerLiable (venomBetweenTeeth : Bool) (snakeStoned : Bool) := venomBetweenTeeth && !snakeStoned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["יהודה", "מחייב"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 12).take 3 = ["אחא", "בר", "יעקב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 20).take 11 = ["ארס", "נחש", "בין", "שיניו", "הוא", "עומד", "לפיכך", "מכיש", "בסייף", "ונחש", "פטור"]) ∧
    (bringerLiable true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 33).take 9 = ["ארס", "נחש", "מעצמו", "מקיא", "לפיכך", "נחש", "בסקילה", "ומכיש", "פטור"]) ∧
    (bringerLiable v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SnakeVenomAndTheOneWhoBrought
