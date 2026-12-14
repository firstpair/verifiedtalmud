import VerifiedTalmud.Catalog
/-! 96b:15. Represent the two opposed rulings by opposite flags. Use true for Rabbi Meir as the speaker. Start with the same baseline attribution and allow each transmission to reverse it. -/
namespace Talmud.RavReversedTransmission
open Catalog

def words : List String := ["רבי", "מאיר", "אומר", "בעבדים", "אומר", "לו", "הרי", "שלך", "לפניך:", "אמר", "רב", "חנינא", "בר", "אבדימי", "אמר", "רב", "הלכה", "כרבי", "מאיר", "ורב", "שביק", "רבנן", "ועביד", "כרבי", "מאיר", "אמרי", "משום", "דברייתא", "איפכא", "תניא", "ורב", "שביק", "מתניתין", "ועביד", "כברייתא", "רב", "מתניתין", "נמי", "איפכא", "תני"]

abbrev assign (reversed meir : Bool) := xor reversed meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 1 = ["מאיר"]) else
  if p = «rav» then decide ((words.drop 10).take 1 = ["רב"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav» = true ∧
     (words.drop 26).take 4 = ["משום", "דברייתא", "איפכא", "תניא"]) ∧
    (assign true m ≠ assign false m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav» = true ∧
     (words.drop 35).take 5 = ["רב", "מתניתין", "נמי", "איפכא", "תני"]) ∧
    ((assign a true = assign b true ∧ assign a false = assign b false) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavReversedTransmission
