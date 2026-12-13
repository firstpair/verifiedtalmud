import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 55b:1–9, Jerusalem Sukkah 5:7.
MODELING: separate a cyclic order of *turns* from an absolute ban
on serving on consecutive days. The latter reading is incompatible
with one distinct watch per bull on each of the first two days.
The eighth day is outside the count of seventy.
-/
namespace Talmud.WatchCycle
open Catalog

abbrev Watch := Fin 24
def bulls (day : Nat) := 14 - day

theorem sheep (d double single : Nat) (lo : 1 ≤ d) (hi : d ≤ 7) :
    (bulls d + 3 + double + single = 24 ∧ 2 * double + single = 14) ↔
      double = 7 - d ∧ single = 2 * d := by
  unfold bulls
  omega

theorem unavoidable_repeat (first second : List Watch)
    (a : first.Nodup) (b : second.Nodup)
    (h : first.length = bulls 1) (k : second.length = bulls 2) :
    ∃ w, w ∈ first ∧ w ∈ second := by
  apply Classical.byContradiction
  intro bad
  have unique : (first ++ second).Nodup := List.nodup_append.mpr ⟨a,b,by
    intro w hw v hv e
    exact bad ⟨v,e ▸ hw,hv⟩⟩
  have bound := unique.length_le_of_subset (l₂ := List.finRange 24)
    (fun {w} _ => List.mem_finRange w)
  rw [List.length_append, h, k, List.length_finRange] at bound
  exact (by decide : ¬bulls 1 + bulls 2 ≤ 24) bound

def serves (w : Watch) (start count : Nat) :=
  ∃ n, start ≤ n ∧ n < start + count ∧ n % 24 = w.val

theorem first_pair (w : Watch) :
    (serves w 0 13 ∧ serves w 13 12) ↔ w.val = 0 := by
  constructor
  · rintro ⟨⟨x,hx,kx,ex⟩,⟨y,hy,ky,ey⟩⟩
    omega
  · intro h
    exact ⟨⟨0,by decide,by decide,h.symm⟩,⟨24,by decide,by decide,h.symm⟩⟩

theorem later_days (start d : Nat) (lo : 2 ≤ d) (hi : d ≤ 6) (w : Watch)
    (today : serves w start (bulls d)) :
    ¬serves w (start + bulls d) (bulls (d+1)) := by
  obtain ⟨x,hx,kx,ex⟩ := today
  rintro ⟨y,hy,ky,ey⟩
  unfold bulls at *
  omega

theorem rotation_gap (x y : Nat) (later : x < y) :
    x % 24 = y % 24 → x + 24 ≤ y := by
  omega

def total := ([1,2,3,4,5,6,7].map bulls).sum
def represents (p : Person) (n : Nat) := p = «rabbi-eliezer-b-hyrcanus» ∧ n = 70

theorem seven_days (n : Nat) (h : represents «rabbi-eliezer-b-hyrcanus» n) :
    total = n ∧ n / 24 = 2 ∧ n % 24 = 22 := by
  rw [h.2]
  decide

theorem two_short (twice thrice n : Nat)
    (h : represents «rabbi-eliezer-b-hyrcanus» n)
    (allWatches : twice + thrice = 24) :
    2 * twice + 3 * thrice = n ↔ twice = 2 ∧ thrice = 22 := by
  rw [h.2]
  omega

/-- Count the zero-indexed occurrences of a watch before the end
of the seven-day cycle. -/
theorem rounds (w : Watch) (i : Nat) :
    w.val + 24 * i < total ↔ i < 2 ∨ (i = 2 ∧ w.val < 22) := by
  rw [show total = 70 from by decide]
  omega

def eligible (authority : Option Person) (w : Watch) :=
  authority = some rabi ∨ (authority = none ∧ 22 ≤ w.val)

theorem distinguish_lotteries (w : Watch) :
    (eligible (some rabi) w ∧ ¬ eligible none w) ↔ w.val + 2 * 24 < total := by
  rw [show total = 70 from by decide]
  simp [eligible]
  omega

theorem lottery_not_decisive :
    (∃ v w : Watch, v ≠ w ∧ eligible none v ∧ eligible none w ∧
      eligible (some rabi) v ∧ eligible (some rabi) w) ∧
    (∃ w, eligible (some rabi) w ∧ ¬eligible none w) := by
  exact ⟨⟨22,23,by unfold eligible; decide⟩,⟨0,by unfold eligible; decide⟩⟩

def after (w winner : Watch) :=
  (if w.val < 22 then 3 else 2) + (if w = winner then 1 else 0)

theorem no_fourth (winner : Watch) :
    (eligible (some rabi) winner ∧ ∀ w, after w winner ≤ 3) ↔ eligible none winner := by
  simp only [eligible, reduceCtorEq, false_or, eq_self, true_and, true_or]
  constructor
  · intro k
    specialize k winner
    unfold after at k
    split at k <;> simp at k <;> omega
  · intro k w
    unfold after
    by_cases e : w = winner
    · subst w
      simp [Nat.not_lt.mpr k]
    · simp [e]
      split <;> decide

/-- The Yerushalmi asks about starting with the two at the next
festival under Rabbi Natan's account. Absence of an eighth-day draw
alone supplies no answer. -/
def procedure (p : Person) (lot : Bool) :=
  (p = «rabbi-natan-habavli» ∧ lot = false) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ lot = true)

theorem unresolved_next (lot : Bool) (h : procedure «rabbi-natan-habavli» lot) :
    ¬procedure «rabbi-yochanan-b-napacha» lot ∧
    (∃ next : Watch, procedure «rabbi-natan-habavli» lot ∧ 22 ≤ next.val) ∧
    (∃ next : Watch, procedure «rabbi-natan-habavli» lot ∧ next.val < 22) := by
  have ne : «rabbi-natan-habavli» ≠ «rabbi-yochanan-b-napacha» := by decide
  refine ⟨?_, ⟨22,h,by decide⟩, ⟨0,h,by decide⟩⟩
  simp [procedure, ne, ne.symm] at h ⊢
  exact h

end Talmud.WatchCycle
