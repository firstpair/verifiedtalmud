import VerifiedTalmud.Catalog
/-! 58a:5–7. The first flag marks a place that touches the source while she walks, the second presuming that blood was carried from place to place. Since transfer is not presumed, impurity follows only direct contact. The flags are as before. The tip of the large toe is different, since when she walks it may touch, so it is impure whatever one presumes about transfer. -/
namespace Talmud.BloodOnTheTipOfTheToe
open Catalog

def paragraph5 : List String := ["על", "עקבה", "ועל", "ראש", "גודלה", "טמאה", "וכו'", "בשלמא", "עקבה", "עביד", "דנגע", "באותו", "מקום", "אלא", "ראש", "גודלה", "מאי", "טעמא", "וכי", "תימא", "זימנין", "דנגע", "בעקבה", "ומי", "מחזקינן", "טומאה", "ממקום", "למקום"]
def paragraph6 : List String := ["והתניא", "היתה", "לה", "מכה", "בצוארה", "שתוכל", "לתלות", "תולה", "על", "כתפה", "שאינה", "יכולה", "לתלות", "אינה", "תולה"]
def paragraph7 : List String := ["ואין", "אומרים", "שמא", "בידה", "נטלתו", "והביאתו", "לשם", "אלא", "שאני", "ראש", "גודלה", "דבהדי", "דפסעה", "עביד", "דמתרמי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev impureToe (touchesWhileWalking presumeTransfer : Bool) : Bool := touchesWhileWalking || presumeTransfer

theorem textualCase (w : Bool) :
    ((words.drop 23).take 5 = ["ומי", "מחזקינן", "טומאה", "ממקום", "למקום"]) ∧
    (impureToe w false = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p : Bool) :
    ((words.drop 51).take 7 = ["שאני", "ראש", "גודלה", "דבהדי", "דפסעה", "עביד", "דמתרמי"]) ∧
    (impureToe true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BloodOnTheTipOfTheToe
