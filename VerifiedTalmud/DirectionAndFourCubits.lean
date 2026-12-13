import VerifiedTalmud.Catalog
/-! 26a:2. Rava transmits Rav Huna’s distinction. With distance measured in cubits and the forward limit represented by the required visual clearance, only the rear test passes exactly from four up to the larger visual limit. The same distinction extends to prayer. The least distance satisfying both bounds is their maximum. -/
namespace Talmud.DirectionAndFourCubits
open Catalog

def words : List String := ["כמה", "ירחיק", "מהן", "ומן", "הצואה", "ארבע", "אמות:", "אמר", "רבא", "אמר", "רב", "סחורה", "אמר", "רב", "הונא", "לא", "שנו", "אלא", "לאחוריו", "אבל", "לפניו", "מרחיק", "מלא", "עיניו", "וכן", "לתפלה"]

def farEnough (ahead : Bool) (distance sight : Nat) := (if ahead then sight else 4) ≤ distance

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  if p = «rav-huna» then decide ((words.drop 14).take 1 = ["הונא"]) else
  false

theorem textualCase (d s : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 5).take 2 = ["ארבע", "אמות:"] ∧
     (words.drop 15).take 9 = ["לא", "שנו", "אלא", "לאחוריו", "אבל", "לפניו", "מרחיק", "מלא", "עיניו"]) ∧
    ((farEnough false d s ∧ ¬ farEnough true d s) ↔ 4 ≤ d ∧ d < s) := by
  refine ⟨by decide, ?_⟩
  simp [farEnough]

theorem consequence (d s : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 19).take 7 = ["אבל", "לפניו", "מרחיק", "מלא", "עיניו", "וכן", "לתפלה"]) ∧
    ((farEnough false d s ∧ farEnough true d s) ↔ max 4 s ≤ d) := by
  refine ⟨by decide, ?_⟩
  simp [farEnough] <;> omega

end Talmud.DirectionAndFourCubits
