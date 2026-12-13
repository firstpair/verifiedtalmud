import VerifiedTalmud.Catalog
/-! 44b:13. With reach measured downward, the two reports about Rav Yehuda’s indicated boundary differ only at the knee itself. At all other positions the two versions share the same strict dividing line. Rejection under the second version always implies rejection under the first. -/
namespace Talmud.TwoKneeBoundaries
open Catalog

def words : List String := ["ועד", "כמה", "מחוי", "רב", "יהודה", "עד", "רכובה", "תניא", "רבי", "אליעזר", "בן", "יעקב", "אומר", "עד", "רכובה", "פסול", "למעלה", "מן", "רכובה", "כשר", "איכא", "דאמרי", "עד", "רכובה", "כשר", "למטה", "מן", "הרכובה", "פסול:"]

def firstDisqualifies (reach knee : Nat) := knee ≤ reach
def otherDisqualifies (reach knee : Nat) := knee < reach

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (r k : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 13).take 7 = ["עד", "רכובה", "פסול", "למעלה", "מן", "רכובה", "כשר"] ∧
     (words.drop 22).take 7 = ["עד", "רכובה", "כשר", "למטה", "מן", "הרכובה", "פסול:"]) ∧
    (¬ (firstDisqualifies r k ↔ otherDisqualifies r k) ↔ r = k) := by
  refine ⟨by decide, ?_⟩
  unfold firstDisqualifies otherDisqualifies
  omega

theorem consequence (r k : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 2).take 5 = ["מחוי", "רב", "יהודה", "עד", "רכובה"] ∧
     (words.drop 20).take 5 = ["איכא", "דאמרי", "עד", "רכובה", "כשר"]) ∧
    (otherDisqualifies r k → firstDisqualifies r k ∧ r ≠ k) := by
  refine ⟨by decide, ?_⟩
  unfold firstDisqualifies otherDisqualifies
  omega

end Talmud.TwoKneeBoundaries
