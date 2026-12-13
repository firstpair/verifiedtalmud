import VerifiedTalmud.Catalog

namespace Talmud.JointClosure
open Catalog
set_option autoImplicit false

/- Model the two joint-action rulings as functions of necessity. -/
def disagreement (p : Person) (anonymous named : Prop → Prop) :=
  p = «shimon-bar-yochai» ∧ (∀ n, anonymous n ↔ n) ∧ (∀ n, ¬named n)

theorem different (a b : Prop → Prop) (h : disagreement «shimon-bar-yochai» a b)
    (n : Prop) : ¬(a n ↔ b n) ↔ n := by simp [h.2.1 n,h.2.2 n]

def completion (p : Person) (weakFull strongFull weakLiable strongLiable : Prop) :=
  p = «rav-huna» ∧ weakFull ∧ ¬strongFull ∧ weakLiable ∧ ¬strongLiable

theorem number_not_enough (w s a b : Prop) (h : completion «rav-huna» w s a b) :
    ¬∃ rule : Nat → Prop, (rule 2 ↔ a) ∧ (rule 2 ↔ b) := by
  rintro ⟨f,ha,hb⟩
  exact h.2.2.2.2 (hb.mp (ha.mpr h.2.2.2.1))

theorem unequal_completion (a b : Prop → Prop) (d : disagreement «shimon-bar-yochai» a b)
    (w s x y : Prop) (h : completion «rav-huna» w s x y) :
    ∀ n, ¬(b n ↔ x) ∧ ¬((a n ↔ x) ∧ (a n ↔ y)) := by
  intro n
  exact ⟨fun e => d.2.2 n (e.mpr h.2.2.2.1),
    fun e => h.2.2.2.2 (e.2.mp (e.1.mpr h.2.2.2.1))⟩

end Talmud.JointClosure
