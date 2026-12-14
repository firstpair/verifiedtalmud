import VerifiedTalmud.Catalog
/-! 43b:9. The flags mark that the tree is young and that the owner changes his mind. Then it can revert, unlike an old tree. The flags mark that a tree was planted and that it came up by itself. Either one is obligated in orla. -/
namespace Talmud.YoungTreeWhoseOwnerChangesMind
open Catalog

def words : List String := ["התם", "אי", "מימליך", "עלה", "לאו", "בת", "מיהדר", "היא", "הכא", "אי", "מימליך", "עלה", "בת", "מיהדר", "היא", "[דהא", "מעיקרא", "לפירי", "קיימא]", "מידי", "דהוה", "אעלו", "מאיליהן", "דתנן", "עלו", "מאיליהן", "חייבין", "בערלה"]

abbrev canRevert (young changesMind : Bool) : Bool := young && changesMind
abbrev orlaApplies (planted selfGrown : Bool) : Bool := planted || selfGrown

theorem textualCase (y c : Bool) :
    ((words.drop 8).take 7 = ["הכא", "אי", "מימליך", "עלה", "בת", "מיהדר", "היא"]) ∧
    (canRevert y c = true ↔ y = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases c <;> decide

theorem consequence (p s : Bool) :
    ((words.drop 24).take 4 = ["עלו", "מאיליהן", "חייבין", "בערלה"]) ∧
    (orlaApplies p s = true ↔ p = true ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.YoungTreeWhoseOwnerChangesMind
