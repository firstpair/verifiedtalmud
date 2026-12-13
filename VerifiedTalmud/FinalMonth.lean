import VerifiedTalmud.Catalog

/-!
# Comparing the time limits in Jerusalem Niddah 4:5, Mishnah only

SOURCE: Rabbi Meir allows even forty or fifty days. Rabbi Yehuda speaks of
the last month. Rabbi Yose and Rabbi Shimon give a two-week limit.
MODELING: treat these as nested inclusive time windows. We allow any final
month length strictly between fourteen and forty days. Meir's window
contains fifty days, with no upper limit inferred from that example.
Only the timing criterion is modeled. No medical claim is inferred.
-/
namespace Talmud.FinalMonth
open Catalog

structure Calendar where
  month : Nat
  span : Nat
  longer : 14 < month
  shorter : month < 40
  exampleBound : 50 ≤ span

def allows (p : Person) (c : Calendar) (days : Nat) : Prop :=
  (p = «rabbi-meir» ∧ days ≤ c.span) ∨
  (p = «rabbi-yehudah-b-ilai» ∧ days ≤ c.month) ∨
  ((p = «rabbi-yose-b-chalafta» ∨ p = «shimon-bar-yochai») ∧ days ≤ 14)

theorem joint_test (c : Calendar) (n : Nat) :
    (allows «rabbi-meir» c n ∧ allows «rabbi-yehudah-b-ilai» c n ∧
      allows «rabbi-yose-b-chalafta» c n ∧ allows «shimon-bar-yochai» c n) ↔ n ≤ 14 := by
  have := c.longer
  have := c.exampleBound
  simp [allows, Catalog.«rabbi-meir», Catalog.«rabbi-yehudah-b-ilai»,
    Catalog.«rabbi-yose-b-chalafta», Catalog.«shimon-bar-yochai»]
  omega

theorem middle_interval (c : Calendar) (n : Nat) :
    (allows «rabbi-meir» c n ∧ allows «rabbi-yehudah-b-ilai» c n ∧
      ¬allows «rabbi-yose-b-chalafta» c n ∧ ¬allows «shimon-bar-yochai» c n) ↔
    14 < n ∧ n ≤ c.month := by
  have := c.shorter
  have := c.exampleBound
  simp [allows, Catalog.«rabbi-meir», Catalog.«rabbi-yehudah-b-ilai»,
    Catalog.«rabbi-yose-b-chalafta», Catalog.«shimon-bar-yochai»]
  omega

theorem forty_through_fifty (c : Calendar) (n : Nat) (lo : 40 ≤ n) (hi : n ≤ 50) :
    ∀ p, allows p c n ↔ p = «rabbi-meir» := by
  have := c.shorter
  have := c.exampleBound
  intro p
  simp [allows, show n ≤ c.span by omega, show ¬n ≤ c.month by omega,
    show ¬n ≤ 14 by omega]

theorem beyond_examples (n : Nat) (h : 50 < n) :
    ∃ c d : Calendar, c.month = d.month ∧
      allows «rabbi-meir» c n ∧ ¬allows «rabbi-meir» d n := by
  refine ⟨⟨30,n,by decide,by decide,by omega⟩, ⟨30,50,by decide,by decide,by decide⟩,
    rfl, Or.inl ⟨rfl, Nat.le_refl n⟩, ?_⟩
  simp [allows]
  omega

end Talmud.FinalMonth
