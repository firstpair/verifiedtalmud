import VerifiedTalmud.Catalog
/-! 78a:16–17. If the venom rests between the snake’s teeth, the one who made it bite is executed by the sword and the snake is exempt. The first flag is that the venom rests in the teeth; the second marks the snake. Rabbi Yehuda of the mishna is taken to be the Tanna Rabbi Yehuda bar Ilai. If the snake discharges the venom by itself, the snake is stoned and the person who made it bite is exempt. -/
namespace Talmud.SnakeVenomAndTheFangHolder
open Catalog

def paragraph16 : List String := ["שיסה", "בו", "את", "הכלב", "וכו':", "אמר", "רב", "אחא", "בר", "יעקב", "כשתמצא", "לומר", "לדברי", "ר'", "יהודה", "ארס", "נחש", "בין", "שיניו", "הוא", "עומד", "לפיכך", "מכיש", "בסייף", "ונחש", "פטור"]
def paragraph17 : List String := ["לדברי", "חכמים", "ארס", "נחש", "מעצמו", "הוא", "מקיא", "לפיכך", "נחש", "בסקילה", "והמכיש", "פטור:"]

def words : List String := paragraph16 ++ paragraph17
abbrev executed (venomInTeeth isSnake : Bool) := if isSnake then !venomInTeeth else venomInTeeth

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 5).take 5 = ["אמר", "רב", "אחא", "בר", "יעקב"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 3 = ["לדברי", "ר'", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 11 = ["ארס", "נחש", "בין", "שיניו", "הוא", "עומד", "לפיכך", "מכיש", "בסייף", "ונחש", "פטור"]) ∧
    (executed true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 8 = ["ארס", "נחש", "מעצמו", "הוא", "מקיא", "לפיכך", "נחש", "בסקילה"]) ∧
    (executed false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SnakeVenomAndTheFangHolder
