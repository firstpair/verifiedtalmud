import VerifiedTalmud.Catalog
/-! 27a:10. The flags mark a disqualifying defect in the husband and in the wife. A blind husband could not make her drink, so a blind wife does not drink. A lame or handless wife does not drink, and so too the husband. She drinks only when neither has such a defect. -/
namespace Talmud.BlindLameOrHandless
open Catalog

def words : List String := ["ת\"ר", "(במדבר", "ה,", "כט)", "אשר", "תשטה", "אשה", "תחת", "אישה", "להקיש", "איש", "לאשה", "ואשה", "לאיש", "למאי", "הלכתא", "אמר", "רב", "ששת", "כשם", "שאם", "הוא", "סומא", "לא", "היה", "משקה", "דכתיב", "(במדבר", "ה,", "יג)", "ונעלם", "מעיני", "אישה", "כך", "היא", "אם", "היתה", "סומא", "לא", "היתה", "שותה", "רב", "אשי", "אמר", "כשם", "שחיגרת", "וגידמת", "לא", "היתה", "שותה", "דכתיב"]

abbrev drinks (husbandDefect wifeDefect : Bool) : Bool := !husbandDefect && !wifeDefect

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 16).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rav-ashi» then decide ((words.drop 41).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (h w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 33).take 8 = ["כך", "היא", "אם", "היתה", "סומא", "לא", "היתה", "שותה"]) ∧
    (drinks h true = false ∧ drinks true w = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

theorem consequence (h w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 41).take 6 = ["רב", "אשי", "אמר", "כשם", "שחיגרת", "וגידמת"]) ∧
    (drinks h w = true ↔ h = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

end Talmud.BlindLameOrHandless
