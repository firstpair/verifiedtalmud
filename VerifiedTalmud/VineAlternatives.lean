import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 1:5:2. Yose reads Rav and Zeira as offering alternative ways of meeting the purpose or movement requirement.
MODEL: Use the corrected reading לכך. Assume cut vegetation and no independent majority of good roofing.
-/
namespace Talmud.VineAlternatives
open Catalog

def ground (v : Person) (purpose moved : Prop) :=
  (v = «rav» ∧ purpose) ∨ (v = «rav-zera» ∧ moved)

def anyGround (p m : Prop) := ground «rav» p m ∨ ground «rav-zera» p m

theorem stricter (p m : Prop) :
    (anyGround p m ∧ ¬ (ground «rav» p m ∧ ground «rav-zera» p m)) ↔
    ¬ (p ↔ m) := by
  simp [anyGround, ground, «rav», «rav-zera»]; grind

theorem localChoice (p m : Nat → Prop) :
    (∀ i, anyGround (p i) (m i)) ↔
    (∀ i, ¬p i → ground «rav-zera» (p i) (m i)) := by
  simp [anyGround, ground, «rav», «rav-zera»]; grind

theorem mixed :
    (∀ i : Nat, anyGround (i=0) (0<i)) ∧
    ¬ (∃ v, ∀ i : Nat, ground v (i=0) (0<i)) := by
  constructor
  · intro i; simp [anyGround, ground]; omega
  · rintro ⟨v,h⟩
    have a := h 0
    have b := h 1
    simp [ground, «rav», «rav-zera»] at a b
    grind

end Talmud.VineAlternatives
