import VerifiedTalmud.Catalog
/-! 93b:7. A true flag selects the reason that a lie would come to light. A false flag selects the reason that the woman investigates before remarrying. The second reason fails here because she may not investigate. -/
namespace Talmud.SingleWitnessForYevama
open Catalog

def words : List String := ["בעו", "מיניה", "מרב", "ששת", "עד", "אחד", "ביבמה", "מהו", "טעמא", "דעד", "אחד", "משום", "דמילתא", "דעבידא", "לאיגלויי", "לא", "משקר", "והכא", "נמי", "לא", "משקר", "או", "דלמא", "טעמא", "דעד", "אחד", "משום", "דאיהי", "דייקא", "ומינסבא", "והכא", "כיון", "דזימנין", "דרחמא", "ליה", "לא", "דייקא", "ומינסבא"]

abbrev accepted (reasonIsExposure : Bool) := reasonIsExposure

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 3).take 1 = ["ששת"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 11).take 10 = ["משום", "דמילתא", "דעבידא", "לאיגלויי", "לא", "משקר", "והכא", "נמי", "לא", "משקר"]) ∧
    (accepted r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 31).take 7 = ["כיון", "דזימנין", "דרחמא", "ליה", "לא", "דייקא", "ומינסבא"]) ∧
    (accepted a ≠ accepted b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SingleWitnessForYevama
