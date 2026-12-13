import VerifiedTalmud.Catalog

namespace Talmud.FastDuties
open Catalog

/- SOURCE: Jerusalem Taanit 2:11:1. The mishnah lists three,
three, then seven fasts. Distinguish members of the weekly watch
from the clan on duty. The sages are left collective.

MODELING: day numbers are ordinals in the series, not dates.
Rank zero means no fast, one means fast without completing, two
means complete. Rank is ordinal and gives no duration. -/
inductive Group where | watch | clan
  deriving DecidableEq
open Group

structure Schedule where
  watchFirst : Nat
  clanFirst : Nat
  watchNext : Nat
  clanNext : Nat
  watchLast : Nat
  clanLast : Nat

def taught (p : Option Person) (s : Schedule) :=
  (p = some «rabbi-yehoshua-b-hananyah» ∧ s = ⟨1,0,2,1,2,2⟩) ∨
  (p = none ∧ s = ⟨0,0,1,0,2,1⟩)

def rank (s : Schedule) (g : Group) (n : Nat) :=
  if n = 0 ∨ n > 13 then 0
  else if n ≤ 3 then (if g = watch then s.watchFirst else s.clanFirst)
  else if n ≤ 6 then (if g = watch then s.watchNext else s.clanNext)
  else if g = watch then s.watchLast else s.clanLast

def active (n : Nat) := 1 ≤ n ∧ n ≤ 13

theorem strict_difference (j s : Schedule)
    (hj : taught (some «rabbi-yehoshua-b-hananyah») j) (hs : taught none s)
    (g : Group) (n : Nat) (h : active n) :
    rank s g n < rank j g n ↔ (if g = watch then n ≤ 6 else 4 ≤ n) := by
  simp [taught] at hj hs
  subst j s
  cases g <;> simp [rank] <;> grind [active]

theorem step_size (j s : Schedule)
    (hj : taught (some «rabbi-yehoshua-b-hananyah») j) (hs : taught none s)
    (g : Group) (n : Nat) (h : active n) :
    rank s g n ≤ rank j g n ∧ rank j g n ≤ rank s g n + 1 := by
  simp [taught] at hj hs
  subst j s
  cases g <;> simp [rank] <;> grind [active]

theorem role_exchange (j s : Schedule)
    (hj : taught (some «rabbi-yehoshua-b-hananyah») j) (hs : taught none s)
    (n : Nat) (_h : active n) :
    rank j clan n = rank s watch n := by
  simp [taught] at hj hs
  subst j s
  simp [rank]

theorem shifted (j s : Schedule)
    (hj : taught (some «rabbi-yehoshua-b-hananyah») j) (hs : taught none s)
    (g : Group) (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 10) :
    rank j g n = rank s g (n+3) ↔ (g = watch ∨ n ≤ 6) := by
  simp [taught] at hj hs
  subst j s
  cases g <;> simp [rank] <;> grind [active]

theorem joint_observation (j s : Schedule)
    (hj : taught (some «rabbi-yehoshua-b-hananyah») j) (hs : taught none s)
    (n : Nat) (h : active n) :
    (∀ g, rank s g n ≠ rank j g n) ↔ 4 ≤ n ∧ n ≤ 6 := by
  have diff (g : Group) : rank s g n ≠ rank j g n ↔
      (if g = watch then n ≤ 6 else 4 ≤ n) := by
    rw [← strict_difference j s hj hs g n h]
    have := step_size j s hj hs g n h
    omega
  constructor
  · intro f
    exact ⟨(diff clan).mp (f clan), (diff watch).mp (f watch)⟩
  · intro k g
    cases g
    · exact (diff watch).mpr k.2
    · exact (diff clan).mpr k.1

/-- Number of duties reaching a given rank in a partial series.
   Each summand counts the intersection with one of the three blocks. -/
def count (s : Schedule) (g : Group) (level n : Nat) :=
  (if level ≤ rank s g 1 then min n 3 else 0) +
  (if level ≤ rank s g 4 then min n 6 - 3 else 0) +
  (if level ≤ rank s g 7 then min n 13 - 6 else 0)

theorem added_completions (j s : Schedule)
    (hj : taught (some «rabbi-yehoshua-b-hananyah») j) (hs : taught none s)
    (n : Nat) (hi : n ≤ 13) :
    count j watch 2 n = count s watch 2 n + (min n 6 - 3) ∧
    count j clan 2 n = count s clan 2 n + (n - 6) := by
  simp [taught] at hj hs
  subst j s
  simp [count,rank] <;> omega

theorem combined_gap (j s : Schedule)
    (hj : taught (some «rabbi-yehoshua-b-hananyah») j) (hs : taught none s)
    (n : Nat) (hi : n ≤ 13) :
    count j watch 2 n + count j clan 2 n =
    count s watch 2 n + count s clan 2 n + (n - 3) := by
  have := added_completions j s hj hs n hi
  omega

theorem attendance_and_completion (j s : Schedule)
    (hj : taught (some «rabbi-yehoshua-b-hananyah») j) (hs : taught none s) :
    (count j watch 1 13, count j watch 2 13) = (13,10) ∧
    (count s watch 1 13, count s watch 2 13) = (10,7) ∧
    (count j clan 1 13, count j clan 2 13) = (10,7) ∧
    (count s clan 1 13, count s clan 2 13) = (7,0) := by
  simp [taught] at hj hs
  subst j s
  decide

/- SOURCE: 2:14:3. Ninth of Av on Friday. The baraita here
assigns finishing to Yose and taking food to Yehuda. The Gemara
explicitly says some teachers reverse the names. Rav Yehuda and
Rav are cited for the ruling by content. The second chain in
Hebrew includes Rabbi Ba, omitted in the English.
MODELING: switching names changes the attribution alone. -/
inductive Outcome where | finish | eatBefore
  deriving DecidableEq
open Outcome

def attribution (switched : Bool) (p : Person) (o : Outcome) :=
  (p = «rabbi-yose-b-chalafta» ∧ o = if switched then eatBefore else finish) ∨
  (p = «rabbi-yehudah-b-ilai» ∧ o = if switched then finish else eatBefore)

def ruling (p : Person) (o : Outcome) :=
  (p = «rav-yehudah-b-yechezkel» ∨ p = rav) ∧ o = finish

theorem winner (switched : Bool) (p : Person) :
    (∃ o, attribution switched p o ∧ ruling «rav-yehudah-b-yechezkel» o ∧ ruling rav o) ↔
      p = if switched then «rabbi-yehudah-b-ilai» else «rabbi-yose-b-chalafta» := by
  cases switched <;> simp [ruling, attribution] <;> grind

theorem unstable_name :
    ¬ ∃ p, ∀ switched, ∃ o,
      attribution switched p o ∧ ruling «rav-yehudah-b-yechezkel» o ∧ ruling rav o := by
  rintro ⟨p,h⟩
  have a : p = «rabbi-yose-b-chalafta» := (winner false p).mp (h false)
  have b : p = «rabbi-yehudah-b-ilai» := (winner true p).mp (h true)
  exact (by decide : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai») (a.symm.trans b)

theorem stable_content (o : Outcome) :
    (∀ switched, ∃ p, attribution switched p o ∧
      ruling «rav-yehudah-b-yechezkel» o ∧ ruling rav o) ↔ o = finish := by
  constructor
  · intro h
    obtain ⟨_,_,_,hr⟩ := h false
    exact hr.2
  · rintro rfl switched
    cases switched
    · exact ⟨«rabbi-yose-b-chalafta»,by simp [attribution,ruling]⟩
    · exact ⟨«rabbi-yehudah-b-ilai»,by simp [attribution,ruling]⟩

end Talmud.FastDuties
