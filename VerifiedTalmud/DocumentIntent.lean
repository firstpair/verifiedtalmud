import VerifiedTalmud.Catalog

namespace Talmud.DocumentIntent
open Catalog

/- SOURCE: Jerusalem Gittin 3:1:1–3. Four defective cases in order:
school example, namesakes, another wife of the same husband, deferred
choice. The term פסול in the subsequent classifications is recorded
as a flag only. Absence of this flag never licenses using the document.
MODELING: Interpolate each reported pattern by a cutoff on four
positions. The last two positions come from inferences, not quotations.
Issi is not identified beyond the spelling in the source. -/

inductive Case where | school | namesakes | otherWife | deferred
  deriving DecidableEq

def depth : Case → Nat
  | .school => 0
  | .namesakes => 1
  | .otherWife => 2
  | .deferred => 3

def flagged (p : Person) (c : Case) :=
  p = «rebbi-abba-b-hinena» ∨ p = «rabbi-shimon-b-lakish» ∨
    (p = rav ∧ c = .deferred)

def inferredClear (p : Person) (c : Case) :=
  p = «rabbi-yochanan-b-napacha» ∧ ¬ flagged p c

def issi (c : Case) := c ≠ .school

theorem cutoffs (c : Case) :
    (flagged «rebbi-abba-b-hinena» c ↔ 0 ≤ depth c) ∧
    (issi c ↔ 1 ≤ depth c) ∧ (flagged rav c ↔ 3 ≤ depth c) ∧
    (inferredClear «rabbi-yochanan-b-napacha» c ↔ depth c < 4) := by
  cases c <;> simp [flagged, inferredClear, issi, depth, rav, «rebbi-abba-b-hinena»,
    «rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»]

theorem chain (c : Case) :
    (flagged rav c → issi c) ∧ (issi c → flagged «rebbi-abba-b-hinena» c) := by
  obtain ⟨a,b,d,_⟩ := cutoffs c
  rw [a,b,d]
  omega

theorem middle (c : Case) : (issi c ∧ ¬ flagged rav c) ↔
    c = .namesakes ∨ c = .otherWife := by
  rw [(cutoffs c).2.1, (cutoffs c).2.2.1]
  cases c <;> simp [depth]

theorem indistinguishable (c : Case) :
    flagged «rabbi-shimon-b-lakish» c ↔ flagged «rebbi-abba-b-hinena» c := by
  simp [flagged]

theorem recover (i j : Nat) (hi : i ≤ 4) (hj : j ≤ 4) :
    (∀ c, i ≤ depth c ↔ j ≤ depth c) ↔ i = j := by
  constructor
  · intro h
    have a := h .school
    have b := h .namesakes
    have c := h .otherWife
    have d := h .deferred
    simp only [depth] at *
    omega
  · rintro rfl _
    rfl

theorem missingCutoff :
    ∃ i : Nat, i ≤ 4 ∧ ∀ c,
      (flagged rav c → i ≤ depth c) ∧ (i ≤ depth c → issi c) ∧
      (i ≤ depth c ↔ c = .otherWife ∨ c = .deferred) := by
  refine ⟨2,by decide,fun c => ?_⟩
  rw [(cutoffs c).2.1,(cutoffs c).2.2.1]
  cases c <;> simp [depth]

end Talmud.DocumentIntent
