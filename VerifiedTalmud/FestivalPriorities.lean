import VerifiedTalmud.Catalog
/-! Chagigah 6a:9–11 and 6b:6–8. MODEL: a fixed budget in
whole silver maot allocated between the two offerings. Keep the
two schools distinct from their founders. Rabbi Yose the Galilean
supplies three distinguishing predicates, not a ranking by price. -/
namespace Talmud.FestivalPriorities
open Catalog

def fits (appearanceFirst : Bool) (a f : Nat) :=
  if appearanceFirst then 2≤a ∧ 1≤f else 1≤a ∧ 2≤f

theorem shared (a f : Nat) : fits true a f ∧ fits false a f ↔ 2≤a ∧ 2≤f := by
  simp [fits]
  omega

theorem fixedBudget (n : Nat) :
    (∃ a f, a+f=n ∧ fits true a f ∧ fits false a f) ↔ n≥4 := by
  constructor
  · rintro ⟨a,f,rfl,h⟩
    have := (shared a f).mp h
    omega
  · intro h
    exact ⟨2,n-2,by omega,(shared ..).mpr (by omega)⟩

theorem variableBudget (n : Nat) :
    (∀ b, ∃ a f, a+f=n ∧ fits b a f) ↔ n≥3 := by
  constructor
  · intro h
    obtain ⟨a,f,rfl,hf⟩ := h true
    simp [fits] at hf
    omega
  · intro h b
    cases b
    · exact ⟨1,n-1,by omega,by simp [fits]; omega⟩
    · exact ⟨2,n-2,by omega,by simp [fits]; omega⟩

inductive Duty | appearance | feast | joy deriving DecidableEq

def profile (p : Person) (d : Duty) : Bool × Bool × Bool :=
  if p=«rabbi-yose-hagelili» then (decide (d=.appearance),decide (d=.feast),decide (d=.joy))
  else (false,false,false)

theorem distinct (d e : Duty) : profile «rabbi-yose-hagelili» d = profile «rabbi-yose-hagelili» e ↔ d=e := by
  cases d <;> cases e <;> decide

theorem enough (d e : Duty) :
    (profile «rabbi-yose-hagelili» d).1 = (profile «rabbi-yose-hagelili» e).1 ∧ (profile «rabbi-yose-hagelili» d).2.1 = (profile «rabbi-yose-hagelili» e).2.1 ↔ d=e := by
  cases d <;> cases e <;> decide

theorem insufficient : ∃ d e : Duty, d≠e ∧ (profile «rabbi-yose-hagelili» d).1 = (profile «rabbi-yose-hagelili» e).1 :=
  ⟨.feast,.joy,by decide⟩

end Talmud.FestivalPriorities
