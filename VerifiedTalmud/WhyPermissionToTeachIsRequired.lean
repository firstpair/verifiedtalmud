import VerifiedTalmud.Catalog
/-! 5b:5. The question assumes mastery. Compare that test with one also requiring permission to issue ritual rulings. The incident motivates an additional authorization requirement. Granting permission removes that obstacle while preserving the knowledge requirement. -/
namespace Talmud.WhyPermissionToTeachIsRequired
open Catalog

def words : List String := ["יורה", "יורה", "אי", "גמיר", "רשותא", "למה", "לי", "למישקל", "משום", "מעשה", "שהיה"]

abbrev qualified216 (learned licensed : Bool) := learned && licensed

theorem textualCase (learned licensed : Bool) :
    ((words.drop 2).take 6 = ["אי", "גמיר", "רשותא", "למה", "לי", "למישקל"]) ∧
    (learned ≠ qualified216 learned licensed ↔ learned = true ∧ licensed = false) := by
  refine ⟨by decide, ?_⟩
  cases learned <;> cases licensed <;> decide

theorem consequence (l : Bool) :
    ((words.drop 0).take 2 = ["יורה", "יורה"] ∧
     (words.drop 8).take 3 = ["משום", "מעשה", "שהיה"]) ∧
    (qualified216 l true = l ∧ qualified216 l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.WhyPermissionToTeachIsRequired
