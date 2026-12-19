import VerifiedTalmud.Catalog
/-! 66b:1, 66b:6. Assume the other sign is satisfied. Scales present in the water suffice for all five examples even if they fall away and do not return. Record the affirmative and negative precepts separately. In the baraita, consuming a fish that lacks the required signs breaches both, even though either wording could mark the food as prohibited. -/
namespace Talmud.ScalesAndTwoCommands
open Catalog

def paragraph1 : List String := ["אקונס", "ואפונס", "כספתיאס", "ואכספטיאס", "ואטונס", "ה\"ז", "מותר"]
def paragraph6 : List String := ["ת\"ר", "ממשמע", "שנאמר", "אכול", "את", "שיש", "לו", "שומע", "אני", "אל", "תאכל", "את", "שאין", "לו", "וממשמע", "שנאמר", "אל", "תאכל", "את", "שאין", "לו", "שומע", "אני", "אכול", "את", "שיש", "לו", "ולמה", "שנאן", "לעבור", "עליו", "בעשה", "ולא", "תעשה"]

def words : List String := paragraph1 ++ paragraph6
def context66ap9 : List String := ["ובדגים", "כל", "שיש", "לו", "סנפיר", "וקשקשת:", "תנו", "רבנן", "אין", "לו", "עכשיו", "ועתיד", "לגדל", "לאחר", "זמן", "כגון", "הסולתנית", "והעפיאן", "ה\"ז", "מותר", "יש", "לו", "עכשיו", "ועתיד", "להשירן", "בשעה", "שעולה", "מן", "המים", "כגון"]
def scales (before after later : Bool) := before || after || later
def breaches (eaten hasSigns : Bool) := if eaten && !hasSigns then (1,1) else (0,0)

theorem shedAtCapture (later : Bool) :
    ((words.drop 0).take 7 = ["אקונס", "ואפונס", "כספתיאס", "ואכספטיאס", "ואטונס", "ה\"ז", "מותר"]) ∧
    (((context66ap9.drop 20).take 9 = ["יש", "לו", "עכשיו", "ועתיד", "להשירן", "בשעה", "שעולה", "מן", "המים"]) ∧ (scales true false later = true ∧ scales false false later = later)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases later <;> decide

theorem doubleExpression (eat signs : Bool) :
    ((words.drop 36).take 5 = ["לעבור", "עליו", "בעשה", "ולא", "תעשה"]) ∧
    (breaches eat signs = (1,1) ↔ eat = true ∧ signs = false) := by
  refine ⟨by decide, ?_⟩
  cases eat <;> cases signs <;> decide

end Talmud.ScalesAndTwoCommands
