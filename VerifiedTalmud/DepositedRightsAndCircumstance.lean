import VerifiedTalmud.Catalog
/-! 27a:6–7. The flags mark that we follow Rav Huna and that circumstances beyond his control prevented him. Rav Huna voids his documents even so; failing to come by choice voids them under either view. The number counts the days beyond the thirty-day deadline he set, so he is late by n + 1 days. Rava says the Merciful One exempts one under compulsion, so for a man prevented by force the documents stand however late he is. -/
namespace Talmud.DepositedRightsAndCircumstance
open Catalog

def paragraph6 : List String := ["גמ׳", "ההוא", "גברא", "דאתפיס", "זכוותא", "בבי", "דינא", "ואמר", "אי", "לא", "אתינא", "עד", "תלתין", "יומין", "ליבטלון", "הני", "זכוותאי", "איתניס", "ולא", "אתא", "אמר", "רב", "הונא", "בטיל", "זכוותיה"]
def paragraph7 : List String := ["אמר", "ליה", "רבא", "אנוס", "הוא", "ואנוס", "רחמנא", "פטריה", "דכתיב", "(דברים", "כב)", "ולנערה", "לא", "תעשה", "דבר"]

def words : List String := paragraph6 ++ paragraph7
abbrev rightsVoid (hunaView preventedByForce : Bool) : Bool := hunaView || !preventedByForce
abbrev deadlineDays : Nat := 30
abbrev lapsed (daysAbsent : Nat) : Bool := decide (deadlineDays < daysAbsent)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 21).take 2 = ["רב", "הונא"]) else
  if p = «rava» then decide ((words.drop 27).take 1 = ["רבא"]) else
  false

theorem textualCase (h f : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 2 = ["בטיל", "זכוותיה"]) ∧
    (rightsVoid h f = true ↔ h = true ∨ f = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 3 = ["ואנוס", "רחמנא", "פטריה"]) ∧
    (lapsed (deadlineDays + n + 1) = true ∧ rightsVoid false true = false) := by
  refine ⟨by decide, ?_⟩
  refine ⟨?_, by decide⟩
  simp only [lapsed, deadlineDays, decide_eq_true_eq]
  omega

end Talmud.DepositedRightsAndCircumstance
