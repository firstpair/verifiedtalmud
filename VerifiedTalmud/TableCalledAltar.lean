import VerifiedTalmud.Catalog
/-! 27a:1. Wood. The table. -/
namespace Talmud.TableCalledAltar
open Catalog

def words : List String := ["דרחמנא", "קרייה", "עץ", "דכתיב", "(יחזקאל", "מא,", "כב)", "המזבח", "עץ", "שלש", "אמות", "גבוה", "וארכו", "שתים", "אמות", "ומקצעותיו", "לו", "וארכו", "וקירותיו", "עץ", "וידבר", "אלי", "זה", "השלחן", "אשר", "לפני", "ה'"]

abbrev wood4388 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["דרחמנא", "קרייה", "עץ"]) ∧
    (wood4388 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 5 = ["זה", "השלחן", "אשר", "לפני", "ה'"]) ∧
    (wood4388 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TableCalledAltar
