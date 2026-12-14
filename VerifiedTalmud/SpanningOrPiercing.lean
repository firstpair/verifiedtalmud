import VerifiedTalmud.Catalog
/-! 58a:15–16. The first flag records that the ground is convenient to use, the second that the obstacle is a wall. Only where a plumb line does not drop straight down the side of the canyon. -/
namespace Talmud.SpanningOrPiercing
open Catalog

def paragraph15 : List String := ["והא", "אנן", "תנן", "מבליעו", "וחוזר", "למידתו", "התם", "ניחא", "תשמישתא", "הכא", "לא", "ניחא", "תשמישתא"]
def paragraph16 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "לא", "שנו", "אלא", "שאין", "חוט", "המשקולת", "יורד", "כנגדו"]

def words : List String := paragraph15 ++ paragraph16
abbrev estimateSuffices (convenientUse wall : Bool) := wall && !convenientUse
abbrev pierces (plumbLineDrops canyon : Bool) := canyon && !plumbLineDrops

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 4 = ["אמר", "שמואל", "לא", "שנו"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 7 = ["התם", "ניחא", "תשמישתא", "הכא", "לא", "ניחא", "תשמישתא"]) ∧
    (estimateSuffices true w = false ∧ (estimateSuffices false w = true ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 8 = ["לא", "שנו", "אלא", "שאין", "חוט", "המשקולת", "יורד", "כנגדו"]) ∧
    (pierces p true = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SpanningOrPiercing
