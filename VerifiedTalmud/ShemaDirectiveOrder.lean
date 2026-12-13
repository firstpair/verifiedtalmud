import VerifiedTalmud.Catalog
/-! 14b:12–15. ARGUMENT Compare the corrected account of Rabbi Shimon with the priority of accepting divine sovereignty. No assumption that the second reason alone determines every pair. -/
namespace Talmud.ShemaDirectiveOrder
open Catalog

inductive Section where | hear | heed | say deriving DecidableEq
inductive Duty where | study | teach | act deriving DecidableEq
abbrev includes (s : Section) (d : Duty) :=
  s = .hear ∨ d = .act ∨ (s = .heed ∧ d = .teach)

def first (p : Person) (x y : Section) :=
  (p = «shimon-bar-yochai» ∧ (∀ d, includes y d → includes x d) ∧ ∃ d, includes x d ∧ ¬includes y d) ∨
  (p = «rabbi-yehoshua-b-korha» ∧ x = .hear ∧ y = .heed)

theorem strict (x y z : Section) (h : first «shimon-bar-yochai» x y) (k : first «shimon-bar-yochai» y z) :
    first «shimon-bar-yochai» x z := by
  have e : «shimon-bar-yochai» ≠ «rabbi-yehoshua-b-korha» := by decide
  obtain ⟨_,a,d,b,c⟩ := h.resolve_right (fun t => e t.1)
  obtain ⟨_,f,_⟩ := k.resolve_right (fun t => e t.1)
  exact .inl ⟨rfl,fun i hi => a i (f i hi),d,b,fun i => c (f d i)⟩

theorem steps : first «shimon-bar-yochai» .hear .heed ∧ first «shimon-bar-yochai» .heed .say := by
  constructor
  · exact .inl ⟨rfl,fun d _ => .inl rfl,.study,by decide⟩
  · exact .inl ⟨rfl,by intro d; cases d <;> decide,.teach,by decide⟩

theorem compatible (x y : Section) (h : first «rabbi-yehoshua-b-korha» x y) : first «shimon-bar-yochai» x y := by
  have ne : «rabbi-yehoshua-b-korha» ≠ «shimon-bar-yochai» := by decide
  obtain ⟨_,rfl,rfl⟩ := h.resolve_left (fun t => ne t.1)
  exact steps.1

theorem more : first «shimon-bar-yochai» .hear .say ∧ ¬ first «rabbi-yehoshua-b-korha» .hear .say := by
  have ne : «rabbi-yehoshua-b-korha» ≠ «shimon-bar-yochai» := by decide
  exact ⟨strict _ _ _ steps.1 steps.2,by simp [first,ne]⟩

end Talmud.ShemaDirectiveOrder
