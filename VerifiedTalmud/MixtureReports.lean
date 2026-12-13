import VerifiedTalmud.Catalog

namespace Talmud.MixtureReports
open Catalog

/- SOURCE: Jerusalem Terumot 10:6:7–8. Ada bar Gershon and
Levi bar Plautus occur in a chain with several colleagues.
Compare its 61/62 verdicts to the separate "more than sixty"
statement in a report of Rabbi Shmuel bar Nahman in Rabbi
Yonatan's name. Do not identify "our colleague Ada" there
with Ada bar Gershon in the first report.

MODELING: use the numbers as printed. Only a conditional
comparison assumes the same counting base. No inference about
what unit or item is included, or about contemporary practice. -/
abbrev Rule := Nat → Prop

def first (via₁ via₂ : Person) (r : Rule) :=
  via₁ = «ada-b-gershon» ∧ via₂ = «rebbi-levi-b-plautus» ∧ ¬ r 61 ∧ r 62

def later (via teacher : Person) (r : Rule) :=
  via = «rabbi-shmuel-b-nahmani» ∧ teacher = «rabbi-yonatan» ∧ ∀ n, 60 < n → r n

def increasing (r : Rule) := ∀ m n, m ≤ n → r m → r n

theorem same_base_impossible (r : Rule)
    (h : first «ada-b-gershon» «rebbi-levi-b-plautus» r) :
    ¬ later «rabbi-shmuel-b-nahmani» «rabbi-yonatan» r := by
  exact fun a => h.2.2.1 (a.2.2 61 (by decide))

theorem unique_cut (r : Rule) (h : first «ada-b-gershon» «rebbi-levi-b-plautus» r)
    (mono : increasing r) (n : Nat) :
    r n ↔ 62 ≤ n := by
  constructor
  · intro a
    by_cases low : n ≤ 61
    · exact (h.2.2.1 (mono n 61 low a)).elim
    · omega
  · intro a
    exact mono 62 n a h.2.2.2

theorem forced_difference (n : Nat) (high : 60 < n) :
    (∀ r s, first «ada-b-gershon» «rebbi-levi-b-plautus» r →
      later «rabbi-shmuel-b-nahmani» «rabbi-yonatan» s → ¬ r n ∧ s n) ↔ n = 61 := by
  constructor
  · intro h
    have a := h (fun t => 62 ≤ t) (fun t => 60 < t)
      ⟨rfl,rfl,by decide,by decide⟩ ⟨rfl,rfl,fun _ => id⟩
    omega
  · rintro rfl r s h k
    exact ⟨h.2.2.1,k.2.2 _ high⟩

theorem shifted_scale (r : Rule)
    (h : first «ada-b-gershon» «rebbi-levi-b-plautus» r) (mono : increasing r) (offset : Nat) :
    later «rabbi-shmuel-b-nahmani» «rabbi-yonatan» (fun n => r (n + offset)) ↔
      1 ≤ offset := by
  constructor
  · intro a
    have := (unique_cut _ h mono _).mp (a.2.2 61 (by decide))
    omega
  · intro hi
    exact ⟨rfl,rfl,fun n hn => (unique_cut _ h mono _).mpr (by omega)⟩

theorem exact_alignment (r : Rule)
    (h : first «ada-b-gershon» «rebbi-levi-b-plautus» r) (mono : increasing r) (offset : Nat) :
    (∀ n, r (n + offset) ↔ 60 < n) ↔ offset = 1 := by
  constructor
  · intro a
    have low := a 60
    have high := a 61
    rw [unique_cut _ h mono] at low high
    omega
  · rintro rfl n
    rw [unique_cut _ h mono]
    omega

/- SOURCE: :3. Preserve the direction of concession separately
from its result. The passage reports agreement on meat both
ways, including opposing formulations that forbid. -/
inductive Wording where | early | correction | finalForm
  deriving DecidableEq
open Wording

def concededTo : Wording → Option Person
  | correction => none
  | _ => some Person.akiva

def meatAllowed (w : Wording) := w = early

theorem recover_report (x y : Wording) :
    (concededTo x = concededTo y ∧ (meatAllowed x ↔ meatAllowed y)) ↔ x = y := by
  cases x <;> cases y <;> simp [concededTo,meatAllowed]

theorem concession_direction :
    (∃ x y, concededTo x = some Person.akiva ∧ concededTo y = some Person.akiva ∧
      meatAllowed x ∧ ¬ meatAllowed y) ∧
    (∃ x y, concededTo x ≠ concededTo y ∧ ¬ meatAllowed x ∧ ¬ meatAllowed y) := by
  exact ⟨⟨early,finalForm,rfl,rfl,rfl,by unfold meatAllowed; decide⟩,
    ⟨correction,finalForm,by decide,by unfold meatAllowed; decide,by unfold meatAllowed; decide⟩⟩

def bulb (via : Person) (who : Option Person) :=
  via = «rebbi-hanina-tortayya» ∧ who = some Person.akiva

theorem no_common_pattern (w : Wording) :
    ¬ ((bulb «rebbi-hanina-tortayya» (some Person.akiva) ↔ meatAllowed w) ∧
       (bulb «rebbi-hanina-tortayya» none ↔ meatAllowed w)) := by
  simp [bulb]

end Talmud.MixtureReports
