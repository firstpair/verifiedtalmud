import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 8:1:4. Being able to inherit is not the same as inheriting
alongside a competing heir. Preserve the opposed reports about practice.
MODEL: a mother leaves a son and a daughter, with no other heirs or costs.
Use divisible estate units when equal halves are required.
-/

namespace Talmud.MaternalShares
open Catalog

def division (judge : Person) (estate son daughter : Nat) :=
  estate = son + daughter ∧
  ((judge = «rabbi-zechariah-b-hakatzav» ∧ son = daughter) ∨
   (judge = «rabbi-yannai» ∧ daughter = 0))

theorem commonResult (estate : Nat) :
    (∃ a b, division «rabbi-zechariah-b-hakatzav» estate a b ∧
      division «rabbi-yannai» estate a b) ↔ estate = 0 := by
  simp [division, «rabbi-zechariah-b-hakatzav», «rabbi-yannai»]

theorem shift (e s d p q : Nat)
    (equal : division «rabbi-zechariah-b-hakatzav» e s d)
    (prior : division «rabbi-yannai» e p q) :
    p = 2*s ∧ p-s = d-q ∧ 2*d = e := by
  simp [division, «rabbi-zechariah-b-hakatzav», «rabbi-yannai»] at *
  omega

def reported (source : Person) (follows : Prop) :=
  (source = «rebbi-mallukh» ∧ follows) ∨
  (source = «rabbi-simon» ∧ ¬follows)

theorem incompatiblePractice :
    ¬∃ yes, reported «rebbi-mallukh» yes ∧ reported «rabbi-simon» yes := by
  simp [reported, «rebbi-mallukh», «rabbi-simon»]

theorem eligibleNotEqual :
    ∃ e s d, division «rabbi-yannai» e s d ∧ 0 < s ∧
      ¬division «rabbi-zechariah-b-hakatzav» e s d := by
  refine ⟨2,2,0,?_,by decide,?_⟩ <;>
    simp [division, «rabbi-zechariah-b-hakatzav», «rabbi-yannai»]

end Talmud.MaternalShares
