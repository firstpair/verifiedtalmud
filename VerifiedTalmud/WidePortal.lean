import VerifiedTalmud.Catalog

namespace Talmud.WidePortal
open Catalog
set_option autoImplicit false

/-! DISPUTE the text leaves the assignment of the two explanations open.
MODEL a reading by the speaker who requires the posts. -/
def broken (postsSpeaker speaker : Person) (posts lintel : Prop) :=
  (postsSpeaker = speaker ∧ ¬posts) ∨ (postsSpeaker ≠ speaker ∧ ¬lintel)

theorem assignment_independent (p l : Prop) :
    (broken «rav-rechumi» «rav-rechumi» p l ↔
      broken «rav-yosef-b-chiyya» «rav-rechumi» p l) ↔ (p ↔ l) := by
  simp [broken,show «rav-yosef-b-chiyya» ≠ «rav-rechumi» by decide]
  <;> grind

theorem common_defect (p l : Prop) (a : Person)
    (h : a = «rav-rechumi» ∨ a = «rav-yosef-b-chiyya») :
    (broken a «rav-rechumi» p l ∧ broken a «rav-yosef-b-chiyya» p l)
    ↔ ¬p ∧ ¬l := by
  have : «rav-rechumi» ≠ «rav-yosef-b-chiyya» := by decide
  unfold broken
  grind

theorem assignment_unknown (p : Person)
    (h : p = «rav-rechumi» ∨ p = «rav-yosef-b-chiyya») :
    ∃ a b, broken a p False True ∧ ¬broken b p False True ∧
      (a = «rav-rechumi» ∨ a = «rav-yosef-b-chiyya») ∧
      (b = «rav-rechumi» ∨ b = «rav-yosef-b-chiyya») := by
  rcases h with rfl | rfl
  · exact ⟨«rav-rechumi»,«rav-yosef-b-chiyya»,by simp [broken]; decide⟩
  · exact ⟨«rav-yosef-b-chiyya»,«rav-rechumi»,by simp [broken]; decide⟩

/-! The subsequent field incident admits two proposed explanations.
Only the width and the point of attachment are modeled. -/
def explains (via : Person) (width : Nat) (side : Prop) :=
  via = «ravin-b-rav-adda» ∧
    ((10 < width ∧ ¬side) ∨ (width = 10 ∧ side))

theorem conditional_width (w : Nat) (s : Prop)
    (h : explains «ravin-b-rav-adda» w s) : 10 < w ↔ ¬s := by
  unfold explains at h
  grind

theorem width_not_forced (n : Nat) :
    explains «ravin-b-rav-adda» (11+n) False ∧
      explains «ravin-b-rav-adda» 10 True := by
  simp [explains]
  <;> omega

theorem shared_side_rule (w : Nat) (s : Prop)
    (h : explains «ravin-b-rav-adda» w s) (both_reject_side : ¬s) : 10 < w :=
  (conditional_width _ _ h).mpr both_reject_side

end Talmud.WidePortal
