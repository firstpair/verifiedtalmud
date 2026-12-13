import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 7:3:5. A dated disposition to sons, a present gift with a
reservation of fruits, and the rejected extension to earnings in divorce.
MODELING: time in discrete units. A remarriage at r continues through the
modeled interval. The earnings proposal is hypothetical throughout.
-/

namespace Talmud.GiftReservation
open Catalog

def evidenced (judge : Person) (explicit dated : Prop) :=
  (judge = «rabbi-yehudah-b-ilai» ∧ explicit) ∨
  (judge = «rabbi-yose-b-chalafta» ∧ (explicit ∨ dated))

theorem dateDispute (e d : Prop) :
    (evidenced «rabbi-yose-b-chalafta» e d ∧ ¬evidenced «rabbi-yehudah-b-ilai» e d)
      ↔ d ∧ ¬e := by
  simp [evidenced, «rabbi-yose-b-chalafta», «rabbi-yehudah-b-ilai»]
  grind

def reserved (teacher : Person) (start death time : Nat) :=
  (teacher = «rabbi-ila-jerusalem» ∨ teacher = «rebbi-bibon-b-cahana») ∧
    start ≤ time ∧ time < death

theorem giftInterval (start death : Nat) :
    (∃ t, reserved «rabbi-ila-jerusalem» start death t) ↔ start < death := by
  constructor
  · rintro ⟨t,_,a,b⟩
    exact Nat.lt_of_le_of_lt a b
  · exact fun h => ⟨start,Or.inl rfl,Nat.le_refl _,h⟩

def exclusive (critic : Person) (remarry : Nat) (claim : Nat → Prop) :=
  critic = «rabbi-ila-jerusalem» ∧ ∀ t, remarry ≤ t → ¬claim t

theorem earningsConflict (start death remarry : Nat) (legalTime : start ≤ remarry) :
    exclusive «rabbi-ila-jerusalem» remarry
      (reserved «rebbi-bibon-b-cahana» start death) ↔ death ≤ remarry := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro early
    exact h.2 remarry (Nat.le_refl _) ⟨Or.inr rfl,legalTime,by omega⟩
  · intro h
    refine ⟨rfl,fun t ht status => ?_⟩
    unfold reserved at status
    omega

theorem uniformFreedom (start death : Nat) :
    (∀ r, start ≤ r → exclusive «rabbi-ila-jerusalem» r
      (reserved «rebbi-bibon-b-cahana» start death)) ↔
    ¬∃ t, reserved «rabbi-ila-jerusalem» start death t := by
  rw [giftInterval]
  constructor
  · intro h
    exact Nat.not_lt.mpr ((earningsConflict start death start (Nat.le_refl _)).mp
      (h start (Nat.le_refl _)))
  · intro h r hr
    exact (earningsConflict start death r hr).mpr (by omega)

end Talmud.GiftReservation
