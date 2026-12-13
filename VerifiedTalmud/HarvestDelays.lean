import VerifiedTalmud.Catalog

namespace Talmud.HarvestDelays
open Catalog

/- SOURCE: Jerusalem Moed Katan 2:2:1–3. An interrupted process is
different from starting fresh. The two years of Simeon ben Yannai
report conduct, not permission. The reversed pitching traditions
are preserved without adjudicating between their rationales.
MODELING: The amount finished is an ordered abstract stage. Do not
supply elapsed hours or identify the actual cause of any failure. -/

def eligible (p : Person) (stage target : Nat) (disrupted : Prop) :=
  p = «rav-zera» ∧ 0 < stage ∧ stage < target ∧ disrupted

def attempted (capacity expected target : Nat) :=
  0 < capacity ∧ capacity < target ∧ target ≤ expected

theorem underestimate (c e t : Nat) (h : attempted c e t) :
    eligible «rav-zera» c t True ∧ 0 < t-c ∧ t-c ≤ e-c := by
  unfold attempted at h
  unfold eligible
  grind

theorem possibleTarget (c e : Nat) :
    (∃ t, eligible «rav-zera» c t True ∧ t ≤ e) ↔ 0 < c ∧ c < e := by
  simp only [eligible,eq_self,true_and,and_true]
  constructor
  · rintro ⟨t,h,k⟩
    omega
  · intro h
    exact ⟨e,h,Nat.le_refl _⟩

structure Years where
  first : Prop
  copiedFirst : Prop
  later : Prop
  dried : Prop

def account (p : Person) (y : Years) :=
  p = «rebbi-simeon-b-rebbi-yannai» ∧ y.first ∧ y.copiedFirst ∧ ¬ y.later ∧ y.dried

theorem noFixedConduct (y : Years) (h : account «rebbi-simeon-b-rebbi-yannai» y) :
    ¬ ∃ fixed : Prop, (y.first ↔ fixed) ∧ (y.later ↔ fixed) := by
  rintro ⟨_,a,b⟩
  exact h.2.2.2.1 (b.mpr (a.mp h.2.1))

theorem observedNotEnough (y : Years) (h : account «rebbi-simeon-b-rebbi-yannai» y)
    (fits : Prop) :
    ∃ stage target, y.copiedFirst ∧ (eligible «rav-zera» stage target True ↔ fits) := by
  by_cases k : fits
  · exact ⟨1,2,h.2.2.1,iff_of_true ⟨rfl,by decide,by decide,trivial⟩ k⟩
  · exact ⟨0,2,h.2.2.1,iff_of_false (fun h => Nat.lt_irrefl 0 h.2.1) k⟩

-- Use opposite assignments to the two objects only.
inductive Vessel where | barrel | pitcher deriving DecidableEq

def pitch (attributed : Person) (switched : Bool) (v : Vessel) :=
  attributed = «shmuel-(amora)» ∧ ((v = .barrel) ↔ switched = false)

theorem reversal (v : Vessel) :
    pitch «shmuel-(amora)» true v ↔ ¬ pitch «shmuel-(amora)» false v := by
  simp [pitch]

theorem determined (v : Vessel) (a b : Bool) :
    (pitch «shmuel-(amora)» a v ↔ pitch «shmuel-(amora)» b v) ↔ a = b := by
  cases a <;> cases b <;> cases v <;> simp [pitch]

end Talmud.HarvestDelays
