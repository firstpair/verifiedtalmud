import VerifiedTalmud.Catalog
/-! 106a:1. For the stated sale by landmarks and boundaries, express the ratio without rounding. Deduction is excluded below one sixth on both readings. Rav Huna groups exact equality with the smaller shortfall. Rav Yehuda groups it with the larger one. With common units, equality is their only point of divergence. -/
namespace Talmud.OneSixthByLandmarks
open Catalog

def words : List String := ["מתני׳", "בסימניו", "ובמצריו", "פחות", "משתות", "הגיעו", "עד", "שתות", "ינכה:"]

def context106ap2 : List String := ["גמ׳", "איתמר", "רב", "הונא", "אמר", "שתות", "כפחות", "משתות", "רב", "יהודה", "אמר", "שתות", "כיותר", "משתות"]
def deduct (includesEquality : Bool) (sale shortage : Nat) :=
  decide (sale < 6 * shortage) || (includesEquality && decide (sale = 6 * shortage))
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context106ap2.drop 2).take 3 = ["רב", "הונא", "אמר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context106ap2.drop 8).take 3 = ["רב", "יהודה", "אמר"]) else
  false

theorem textualCase (s d : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 3 = ["פחות", "משתות", "הגיעו"]) ∧
    (6*d < s → deduct true s d = false ∧ deduct false s d = false) := by
  refine ⟨by decide, ?_⟩
  simp [deduct]
  omega

theorem consequence (s d : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 3 = ["עד", "שתות", "ינכה:"]) ∧
    (deduct true s d ≠ deduct false s d ↔ s = 6*d) := by
  refine ⟨by decide, ?_⟩
  simp [deduct] <;> omega

end Talmud.OneSixthByLandmarks
