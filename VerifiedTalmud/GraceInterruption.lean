import VerifiedTalmud.Catalog

namespace Talmud.GraceInterruption
open Catalog

/- SOURCE: Pesachim 103b:1–4.
MODELING: One or more cups at the meal plus a distinct final one. Count blessings over wine only. The students’ rule reported by Yeiva is applied in Mar Zutra’s account. The other counts describe conduct, not uniform legal requirements. -/

def account (via source : Person) (interrupted : Prop) :=
  via = «rav-yeiva-the-elder» ∧ source = «rav» ∧ interrupted
def allocation (person : Person) (cups count : Nat) :=
  2 ≤ cups ∧ ((person = «mar-zutra» ∧ count = 2) ∨ (person = «rav-ashi» ∧ count = 1))
def tally (interruptions total : Nat) := total = interruptions+1

theorem reset (n : Nat) (h : account «rav-yeiva-the-elder» «rav» (n > 0)) (count : Nat)
    (k : tally n count) : ¬ allocation «rav-ashi» 2 count := by
  have e : «rav-ashi» ≠ «mar-zutra» := by decide
  simp [allocation,e]
  unfold account at h
  unfold tally at k
  omega

theorem identify (n cups count : Nat)
    (h : allocation «mar-zutra» cups count) (k : tally n count) : n = 1 := by
  have e : «mar-zutra» ≠ «rav-ashi» := by decide
  simp [allocation,e] at h
  unfold tally at k
  omega

theorem eachCup (cups : Nat) (distinct : 2 ≤ cups) :
    (allocation «mar-zutra» cups cups ↔ cups = 2) ∧
    ¬ allocation «rav-ashi» cups cups := by
  have e : «mar-zutra» ≠ «rav-ashi» := by decide
  simp [allocation,e,Ne.symm e,distinct]
  omega

end Talmud.GraceInterruption
