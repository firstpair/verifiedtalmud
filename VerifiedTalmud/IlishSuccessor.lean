import VerifiedTalmud.Catalog

namespace Talmud.IlishSuccessor
open Catalog
set_option autoImplicit false

/-! SOURCE the first recipient can inherit. MODEL the entire estate in
discrete units, with a proper positive share for each side under division.
No exact percentage is assigned to Rav Ilish's initial suggestion. -/
def outcome (speaker : Person) (estate heirs second : Nat) :=
  heirs + second = estate ∧
  ((speaker = «rav-ilish» ∧ 0 < heirs ∧ 0 < second) ∨ (speaker = «rava» ∧ second = 0))

theorem range (e s : Nat) :
    (∃ h, outcome «rav-ilish» e h s) ↔ 0 < s ∧ s < e := by
  simp only [outcome,show «rav-ilish» ≠ «rava» by decide]
  constructor
  · rintro ⟨h,k⟩
    grind
  · intro h
    exact ⟨e-s,by grind⟩

theorem recovery (e h k s t : Nat)
    (x : outcome «rav-ilish» e h s) (y : outcome «rava» e k t) :
    k-h = s ∧ h < k ∧ t = 0 := by
  have : «rav-ilish» ≠ «rava» := by decide
  unfold outcome at x y
  grind

theorem no_equal_assumption (n : Nat) :
    outcome «rav-ilish» (n+3) (n+2) 1 ∧ n+2 ≠ 1 := by
  exact ⟨⟨by omega,Or.inl ⟨rfl,by omega,by omega⟩⟩,by omega⟩

end Talmud.IlishSuccessor
