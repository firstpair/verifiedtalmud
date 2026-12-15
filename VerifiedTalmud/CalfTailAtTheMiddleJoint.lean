import VerifiedTalmud.Catalog
/-! 40b:18. Hanina ben Antigonos locates it in the middle of the thigh. Measure both distances from the tail base and use the strict shortfall described here. -/
namespace Talmud.CalfTailAtTheMiddleJoint
open Catalog

def words : List String := ["מתני׳", "זנב", "העגל", "שאינה", "מגעת", "לערקוב", "אמרו", "חכמים", "כל", "מרבית", "עגלים", "כן", "כל", "זמן", "שיהו", "מגדלין", "הן", "נמתחות", "איזהו", "ערקוב", "שאמרו", "ר'", "חנינא", "בן", "אנטיגנוס", "אומר", "בערקוב", "שבאמצע", "הירך:"]

abbrev authority := «rabbi-hanina-b-antigonos»
abbrev landmark := words.drop 26
abbrev blemish (reach joint : Nat) := reach < joint

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 21).take 4 = ["ר'", "חנינא", "בן", "אנטיגנוס"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 18).take 3 = ["איזהו", "ערקוב", "שאמרו"] ∧
     (words.drop 26).take 3 = ["בערקוב", "שבאמצע", "הירך:"]) ∧
    (authority = «rabbi-hanina-b-antigonos» ∧ landmark = ["בערקוב","שבאמצע","הירך:"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r j : Nat) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 1).take 5 = ["זנב", "העגל", "שאינה", "מגעת", "לערקוב"]) ∧
    (¬ blemish j j ∧ (blemish r j ↔ r + 1 ≤ j)) := by
  refine ⟨by decide, ?_⟩
  unfold blemish
  omega

end Talmud.CalfTailAtTheMiddleJoint
