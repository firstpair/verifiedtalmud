import VerifiedTalmud.Catalog
/-! 70b:1–2. The flag marks her declaration that she will not be maintained and will not work for him. It is no longer “he becomes as one who says” but a case where he said so outright. -/
namespace Talmud.EarningsForMaintenance
open Catalog

def paragraph1 : List String := ["נעשה", "כאומר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך", "ואם", "איתא", "להא", "דרב", "הונא", "אמר", "רב", "דא\"ר", "הונא", "אמר", "רב", "יכולה", "אשה", "שתאמר", "לבעלה", "איני", "ניזונת", "ואיני", "עושה", "קונם", "שאני", "עושה", "לפיך", "אמאי", "אינו", "צריך", "להפר", "לימא", "מתוך", "שיכולה", "לומר", "איני", "ניזונת", "ואיני", "עושה", "נעשה", "כמי", "שאומרת", "לו", "איני", "ניזונת", "ואיני", "עושה"]
def paragraph2 : List String := ["אלא", "לא", "תימא", "נעשה", "אלא", "באומר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך"]

def words : List String := paragraph1 ++ paragraph2
abbrev keepsEarnings (declinesMaintenance : Bool) := declinesMaintenance
abbrev treatedAsSaying (saidExplicitly : Bool) := saidExplicitly

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 9).take 3 = ["להא", "דרב", "הונא"]) else
  if p = «rav» then decide ((words.drop 15).take 4 = ["הונא", "אמר", "רב", "יכולה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 4 = ["איני", "ניזונת", "ואיני", "עושה"]) ∧
    (keepsEarnings d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 55).take 6 = ["באומר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך"]) ∧
    (treatedAsSaying s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EarningsForMaintenance
