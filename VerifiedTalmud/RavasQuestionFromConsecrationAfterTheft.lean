import VerifiedTalmud.Catalog
/-! 55b:6. Fix the sequence theft, consecration, then slaughter or sale. Measure positive value in common units. Test only the ownership and consecration prerequisites under the proposed account of despair. Rava is raising an objection. -/
namespace Talmud.RavasQuestionFromConsecrationAfterTheft
open Catalog

def words : List String := ["מתיב", "רבא", "גנב", "והקדיש", "ואחר", "כך", "טבח", "ומכר", "משלם", "תשלומי", "כפל", "ואינו", "משלם", "תשלומי", "ארבעה", "וחמשה", "ותני", "עלה", "בחוץ", "כי", "האי", "גוונא", "ענוש", "כרת", "ואי", "אמרת", "יאוש", "כדי", "לא", "קני", "כרת", "מאי", "עבידתיה"]

abbrev payment (value : Nat) := 2*value
abbrev possibleKaret (acquired consecrated : Bool) := acquired && consecrated

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["מתיב", "רבא"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 8 = ["משלם", "תשלומי", "כפל", "ואינו", "משלם", "תשלומי", "ארבעה", "וחמשה"]) ∧
    (0 < v → payment v < 4*v ∧ payment v < 5*v) := by
  refine ⟨by decide, ?_⟩
  unfold payment; omega

theorem consequence (a c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 9 = ["ואי", "אמרת", "יאוש", "כדי", "לא", "קני", "כרת", "מאי", "עבידתיה"]) ∧
    (possibleKaret a c = true → a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.RavasQuestionFromConsecrationAfterTheft
