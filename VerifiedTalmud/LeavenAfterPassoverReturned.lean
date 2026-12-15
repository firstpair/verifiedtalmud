import VerifiedTalmud.Catalog
/-! 105a:16. The first flag marks stolen leavened bread, the second that Passover passed over it. Leaven over which Passover passed is forbidden for benefit and worth nothing. The first flag marks that the stolen item is still there, the second that it is now worthless. If it is there he may say “here is yours before you”, even though it has lost its value. -/
namespace Talmud.LeavenAfterPassoverReturned
open Catalog

def words : List String := ["ואמר", "רבא", "הרי", "אמרו", "גזל", "חמץ", "ועבר", "עליו", "הפסח", "אומר", "לו", "הרי", "שלך", "לפניך", "בעי", "רבא"]

abbrev worthless (leaven passoverPassed : Bool) : Bool := leaven && passoverPassed
abbrev returnSuffices (stillThere worthlessNow : Bool) : Bool := stillThere

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ואמר", "רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 5 = ["גזל", "חמץ", "ועבר", "עליו", "הפסח"]) ∧
    (worthless true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["אומר", "לו", "הרי", "שלך", "לפניך"]) ∧
    (returnSuffices true w = true ∧ returnSuffices false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LeavenAfterPassoverReturned
