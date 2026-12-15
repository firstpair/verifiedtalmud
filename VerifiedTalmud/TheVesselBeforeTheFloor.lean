import VerifiedTalmud.Catalog
/-! 48a:4–7. Compare two recovered spills. Direct means initial reception in a vessel. Hold the other requirements fixed and test the blood source separately. Use all eligible blood as the total. This is the requirement for initial collection, distinct from the later spill. -/
namespace Talmud.TheVesselBeforeTheFloor
open Catalog

def paragraph4 : List String := ["תנן", "התם", "נשפך", "הדם", "על", "הרצפה", "ואספו", "פסול", "מן", "הכלי", "על", "הרצפה", "ואספו", "כשר"]
def paragraph5 : List String := ["מה\"מ", "דת\"ר", "(ויקרא", "ד,", "ה)", "ולקח", "מדם", "הפר", "מדם", "הנפש", "ולא", "מדם", "העור", "ולא", "מדם", "התמצית"]
def paragraph6 : List String := ["מדם", "הפר", "דם", "מהפר", "יקבלנו", "דאי", "סלקא", "דעתך", "מדם", "הפר", "מדם", "ואפילו", "מקצת", "דם", "והאמר", "רב", "יהודה", "המקבל", "צריך", "שיקבל", "את", "כל", "דמו", "של", "פר", "שנאמר", "(ויקרא", "ד,", "ז)", "ואת", "כל", "דם", "הפר", "ישפוך", "אל", "יסוד", "מזבח"]
def paragraph7 : List String := ["אלא", "ש\"מ", "מאי", "מדם", "הפר", "דם", "מהפר", "יקבלנו", "וקסבר", "גורעין", "ומוסיפין", "ודורשין"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev survivesSpill (life direct : Bool) := life && direct
abbrev full (total taken : Nat) := taken = total

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 45).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 2).take 12 = ["נשפך", "הדם", "על", "הרצפה", "ואספו", "פסול", "מן", "הכלי", "על", "הרצפה", "ואספו", "כשר"] ∧
     (words.drop 22).take 8 = ["מדם", "הנפש", "ולא", "מדם", "העור", "ולא", "מדם", "התמצית"]) ∧
    (survivesSpill l true ≠ survivesSpill l false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (t n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 44).take 11 = ["והאמר", "רב", "יהודה", "המקבל", "צריך", "שיקבל", "את", "כל", "דמו", "של", "פר"] ∧
     (words.drop 72).take 3 = ["דם", "מהפר", "יקבלנו"]) ∧
    (n < t → ¬ full t n) := by
  refine ⟨by decide, ?_⟩
  unfold full
  omega

end Talmud.TheVesselBeforeTheFloor
