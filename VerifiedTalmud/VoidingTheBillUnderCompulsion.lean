import VerifiedTalmud.Catalog
/-! 34a:6–7. The flags say the husband himself voided the bill and that a disclosure of intent counts. Rav Sheshet required a second bill, which shows the first was void on Rava’s view of the case. Rav Sheshet does not void other people’s bills: the husband voided it himself, so no rule about disclosure of intent follows. -/
namespace Talmud.VoidingTheBillUnderCompulsion
open Catalog

def paragraph6 : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דרב", "ששת", "אשקליה", "גיטא", "לההוא", "גברא", "בעל", "כרחיה", "ואמר", "להו", "לסהדי", "הכי", "אמר", "לכו", "רב", "ששת", "לבטל", "גיטא", "ואצרכיה", "רב", "ששת", "גיטא", "אחרינא"]
def paragraph7 : List String := ["ואביי", "אטו", "רב", "ששת", "מבטל", "גיטא", "דאינשי", "הוה", "איהו", "בטלה", "והאי", "דקאמר", "להו", "הכי", "משום", "דפנוי"]

def words : List String := paragraph6 ++ paragraph7
abbrev voided (husbandVoided disclosureCounts : Bool) : Bool := husbandVoided || disclosureCounts

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "מנא"]) else
  if p = «rav-sheshet» then decide ((words.drop 5).take 3 = ["דרב", "ששת", "אשקליה"]) else
  if p = «abaye» then decide ((words.drop 28).take 3 = ["ואביי", "אטו", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 23).take 5 = ["ואצרכיה", "רב", "ששת", "גיטא", "אחרינא"]) ∧
    (voided false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 36).take 8 = ["איהו", "בטלה", "והאי", "דקאמר", "להו", "הכי", "משום", "דפנוי"]) ∧
    (voided true false = true ∧ voided false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VoidingTheBillUnderCompulsion
