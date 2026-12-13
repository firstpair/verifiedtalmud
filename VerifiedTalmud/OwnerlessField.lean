import VerifiedTalmud.Catalog

namespace Talmud.OwnerlessField
open Catalog

/- SOURCE: Jerusalem Nedarim 4:10:1–4. Distinguish passage of title,
retraction and intent at the time of a vow. Preserve separate attributions
on these topics. Do not combine them into a single effective rule.
MODELING: Discrete event dates. A date denotes the state after the named
event. The three-day window uses completed days. Treat Dayana's answer
as allowing some later retraction without positing an unlimited right. -/

def left (speaker : Person) (declare acquire now : Nat) :=
  (speaker = «rabbi-meir» ∧ declare ≤ now) ∨
  (speaker = «rabbi-yose-b-chalafta» ∧ acquire ≤ now)

theorem titleWindow (d a t : Nat) :
    (left «rabbi-meir» d a t ∧ ¬ left «rabbi-yose-b-chalafta» d a t) ↔ d ≤ t ∧ t < a := by
  simp [left, «rabbi-meir», «rabbi-yose-b-chalafta»]

theorem noGap (d a : Nat) (order : d ≤ a) :
    (∀ t, left «rabbi-meir» d a t ↔ left «rabbi-yose-b-chalafta» d a t) ↔ d = a := by
  simp [left, «rabbi-meir», «rabbi-yose-b-chalafta»]
  constructor
  · intro h
    have := h d
    omega
  · rintro rfl _
    rfl

-- The vow need not cover everything still technically owned.
def covers (p : Person) (vow declare : Nat) :=
  p = «rabbi-yose-b-chalafta» ∧ vow < declare

theorem intentBeforeAcquisition (d v a : Nat) (order : d < v) (waiting : v < a) :
    ¬ left «rabbi-yose-b-chalafta» d a v ∧ ¬ covers «rabbi-yose-b-chalafta» v d := by
  simp [left,covers, «rabbi-meir», «rabbi-yose-b-chalafta»]
  omega

abbrev Policy := Nat → Prop

def reading (p : Person) (r : Policy) :=
  (∀ d, d < 3 → r d) ∧
  ((p = «rav-zera» ∧ ∀ d, 3 ≤ d → ¬ r d) ∨
    (p = «rebbi-simeon-dayana» ∧ ∃ d, 3 ≤ d ∧ r d))

theorem strictExtension (r s : Policy) (h : reading «rav-zera» r)
    (k : reading «rebbi-simeon-dayana» s) :
    (∀ d, r d → s d) ∧ ∃ d, s d ∧ ¬ r d := by
  simp [reading, «rav-zera», «rebbi-simeon-dayana»] at h k
  obtain ⟨hs,d,hd,yes⟩ := k
  refine ⟨fun i hi => hs i ?_, d, yes,h.2 d hd⟩
  exact Nat.lt_of_not_ge (fun ge => h.2 i ge hi)

theorem laterNotForever (d : Nat) (late : 3 ≤ d) :
    ∃ r, reading «rebbi-simeon-dayana» r ∧ r d ∧ ¬ r (d+1) := by
  refine ⟨fun i => i ≤ d, ⟨fun i hi => by omega,.inr ⟨rfl,d,late,Nat.le_refl _⟩⟩,?_,?_⟩ <;> omega

-- A specified term: while it is still running, either person's
-- acquisition ends retraction. Expiry itself is outside this test.
def term (self other d : Nat) := d < self ∧ d < other

theorem termCompared (r : Policy) (h : reading «rav-zera» r) (a b : Nat) :
    (∀ d, term a b d ↔ r d) ↔ min a b = 3 := by
  simp [reading, «rav-zera», «rebbi-simeon-dayana»] at h
  have charac (d : Nat) : r d ↔ d < 3 :=
    ⟨fun hd => Nat.lt_of_not_ge (fun ge => h.2 d ge hd), h.1 d⟩
  simp only [charac,term]
  constructor
  · intro k
    have := k 2
    have := k 3
    omega
  · intro h' d
    omega

end Talmud.OwnerlessField
