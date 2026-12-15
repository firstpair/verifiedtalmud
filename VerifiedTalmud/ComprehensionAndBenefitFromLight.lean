import VerifiedTalmud.Catalog
/-! 24b:4–5. On the proposed response attributed to Rabbi Yehuda, the Chariot case turns on understanding. Hold lack of sight fixed. Treat benefit from the luminaries as a separate disputed premise. This models the answer at this stage without deciding who receives benefit. -/
namespace Talmud.ComprehensionAndBenefitFromLight
open Catalog

def paragraph4 : List String := ["סומא", "פורס", "על", "שמע", "וכו':", "תניא", "אמרו", "לו", "לרבי", "יהודה", "הרבה", "צפו", "לדרוש", "במרכבה", "ולא", "ראו", "אותה", "מימיהם"]
def paragraph5 : List String := ["ור'", "יהודה", "התם", "באבנתא", "דליבא", "תליא", "מילתא", "והא", "קא", "מיכוין", "וידע", "הכא", "משום", "הנאה", "הוא", "והא", "לית", "ליה", "הנאה"]

def words : List String := paragraph4 ++ paragraph5
abbrev grounds (chariot understands benefits : Bool) := if chariot then understands else benefits

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 4 = ["אמרו", "לו", "לרבי", "יהודה"] ∧
     (words.drop 10).take 8 = ["הרבה", "צפו", "לדרוש", "במרכבה", "ולא", "ראו", "אותה", "מימיהם"]) ∧
    (grounds true true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (u b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 5 = ["התם", "באבנתא", "דליבא", "תליא", "מילתא"] ∧
     (words.drop 29).take 4 = ["הכא", "משום", "הנאה", "הוא"]) ∧
    (grounds true u b = true ∧ grounds false u b = false ↔ u = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases b <;> decide

end Talmud.ComprehensionAndBenefitFromLight
