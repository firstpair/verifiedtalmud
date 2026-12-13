import VerifiedTalmud.Catalog

namespace Talmud.OathRetraction
open Catalog

/- SOURCE: Jerusalem Shevuot 4:2:1,4–5. Rabbi Shimon
explains the single liability for repeated denials in court
by loss of the ability to retract. Rabbi Yudan of Cappadocia
asks about oaths formulated by the speaker in court. The
reply allows repeated admission in that case. Rabbi Yirmeyah
raises a mixed sequence separately.

MODELING: compare only cases with a final denial, except for
the explicit admission branch outside court. Extend the five
repetitions to n. Count each opportunity up to and including
the first decisive denial, if there is one. -/
def liability (attempts openSlots : Nat) := min attempts openSlots

inductive Situation where | court | ownWords
  deriving DecidableEq
open Situation

def result (p : Person) (s : Situation) (n cost : Nat) :=
  (p = «shimon-bar-yochai» ∧ s = court ∧ cost = liability n 1) ∨
  (p = «rebbi-yudan-from-kappadokia» ∧ s = ownWords ∧ cost = liability n n)

theorem divergence (n a b : Nat)
    (x : result «shimon-bar-yochai» court n a)
    (y : result «rebbi-yudan-from-kappadokia» ownWords n b) :
    a ≤ b ∧ (a < b ↔ 2 ≤ n) ∧ b-a = n-1 := by
  simp [result,liability] at x y
  omega

theorem five (a b : Nat)
    (x : result «shimon-bar-yochai» court 5 a)
    (y : result «rebbi-yudan-from-kappadokia» ownWords 5 b) :
    a = 1 ∧ b = 5 := by
  simp [result,liability] at x y
  exact ⟨x,y⟩

theorem court_alone_insufficient (n : Nat) (h : 2 ≤ n) :
    ¬ ∃ a, result «shimon-bar-yochai» court n a ∧
      result «rebbi-yudan-from-kappadokia» ownWords n a := by
  rintro ⟨a,x,y⟩
  exact Nat.lt_irrefl _ ((divergence _ _ _ x y).2.1.mpr h)

def outsideCount (n : Nat) (admits : Bool) := if admits then 0 else n

theorem matches_outside (n b : Nat) (h : 0 < n)
    (y : result «rebbi-yudan-from-kappadokia» ownWords n b) (admits : Bool) :
    outsideCount n admits = b ↔ admits = false := by
  simp [result,liability] at y
  cases admits <;> simp [outsideCount,y] <;> omega

theorem recover_slots (n k c : Nat) (fewer : c < n) :
    liability n k = c ↔ k = c := by
  unfold liability
  omega

/- MODELING: the separate counts do not specify whether a
second block creates a fresh opportunity after the first.
A policy on two counts must match all pure sequences. Test
only this constraint, leaving the mixed question open. -/
def agrees (f : Nat → Nat → Nat) :=
  (∀ n, f n 0 = liability n n) ∧ ∀ n, f 0 n = liability n 1

def mixedQuestion (p : Person) (x y : Nat) :=
  p = «rabbi-yirmeyah» ∧ x = 5 ∧ y = 5

theorem mixed_open (x y : Nat) (q : mixedQuestion «rabbi-yirmeyah» x y) :
    ∃ f g, agrees f ∧ agrees g ∧ f x y ≠ g x y := by
  obtain ⟨_,rfl,rfl⟩ := q
  refine ⟨fun n k => n + min k 1,fun n k => max n (min k 1),?_,?_,by decide⟩
  · simp [agrees,liability]
  · simp [agrees,liability]

end Talmud.OathRetraction
