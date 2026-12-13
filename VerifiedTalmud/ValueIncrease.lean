import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 2:1:15. Yohanan and Resh Lakish use volume and perceptible improvement in taste respectively.
MODEL: Represent an actual proportional allocation by the non-tithe share of the gain, leaving the ratio unspecified.
-/
namespace Talmud.ValueIncrease
open Catalog

def outside (v : Person) (volume taste : Bool) (share : Nat) :=
  if (if v = «rabbi-yochanan-b-napacha» then volume else taste) then share else 0

theorem disagreement (a b : Bool) (k : Nat) :
    outside «rabbi-yochanan-b-napacha» a b k ≠ outside «rabbi-shimon-b-lakish» a b k ↔
      a ≠ b ∧ 0 < k := by
  cases a <;> cases b <;> simp [outside, «rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»] <;> omega

theorem conserves (v : Person) (a b : Bool) (k gain : Nat) (h : k ≤ gain) :
    outside v a b k + (gain - outside v a b k) = gain := by
  unfold outside
  split <;> split <;> omega

theorem testCase (k : Nat) (v t : Bool)
    (h : outside «rabbi-shimon-b-lakish» v t k > outside «rabbi-yochanan-b-napacha» v t k) :
    t ∧ ¬ v := by
  cases v <;> cases t <;> simp [outside, «rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»] at *

end Talmud.ValueIncrease
