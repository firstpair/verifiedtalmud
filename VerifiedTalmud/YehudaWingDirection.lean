import VerifiedTalmud.Catalog
/-! 141a:1–2. For a hovering bird distinguish overhead contact from lateral contact. Model Rav Yehuda’s resolution as requiring overhead contact. The comparison rule treats any contact as sufficient. Compare two cases in which the wings touch. Under Rav Yehuda’s distinction the exempt case must have lateral contact alone. -/
namespace Talmud.YehudaWingDirection
open Catalog

def paragraph1 : List String := ["ליתני", "רובדי", "אילן", "וכ\"ש", "מעופפת", "מעופפת", "איצטריך", "ליה", "דאפי'", "כנפיה", "נוגעות", "בקן", "פטור", "מלשלח"]
def paragraph2 : List String := ["והאנן", "תנן", "בזמן", "שכנפיה", "נוגעות", "בקן", "חייב", "לשלח", "אמר", "רב", "יהודה", "כי", "קתני", "מתניתין", "בנוגע", "מן", "הצד:"]

def words : List String := paragraph1 ++ paragraph2
abbrev sendMother (sage : Person) (above side : Bool) : Bool := decide (sage = «rav-yehudah-b-yechezkel») && (above || side) && above

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 24).take 1 = ["יהודה"]) else
  false

theorem textualCase (above side : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 9).take 5 = ["כנפיה", "נוגעות", "בקן", "פטור", "מלשלח"] ∧
     (words.drop 28).take 3 = ["בנוגע", "מן", "הצד:"]) ∧
    ((above || side) ≠ sendMother «rav-yehudah-b-yechezkel» above side ↔ above = false ∧ side = true) := by
  refine ⟨by decide, ?_⟩
  cases above <;> cases side <;> decide

theorem consequence (a b c d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 20).take 5 = ["חייב", "לשלח", "אמר", "רב", "יהודה"]) ∧
    (((a || b) = true ∧ (c || d) = true ∧ sendMother «rav-yehudah-b-yechezkel» a b = true ∧ sendMother «rav-yehudah-b-yechezkel» c d = false) ↔ a = true ∧ c = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.YehudaWingDirection
