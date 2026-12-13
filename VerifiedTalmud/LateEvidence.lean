import VerifiedTalmud.Catalog

namespace Talmud.LateEvidence
open Catalog

/- SOURCE: Jerusalem Sanhedrin 3:11:1, 3:12:1–3. The Hebrew
attributes both objections to Rabban Shimon ben Gamliel. The
English shortens his name in 3:12. Distinguish late discovery
from withholding. The three reported positions are anonymous.

MODELING: assume proof is produced. The third position ("unless")
constrains permission in one direction only. For the deadline
count days from one and include day thirty. -/
structure Filing where
  day : Nat
  positive : 0 < day
  ignoranceShown : Prop

def within (x : Filing) := x.day ≤ 30

def respectsIgnorance (admit : Filing → Prop) :=
  ∀ x, admit x → x.ignoranceShown

theorem independent_tests (n : Nat) (late : 30 < n) :
    ∃ a b : Filing, within a ∧ ¬ a.ignoranceShown ∧
      ¬ within b ∧ b.ignoranceShown ∧ b.day = n :=
  ⟨⟨30,by decide,False⟩,⟨n,by omega,True⟩,Nat.le_refl _,id,
    Nat.not_le.mpr late,trivial,rfl⟩

theorem permission_bounds (x : Filing) :
    (∃ admit, respectsIgnorance admit ∧ admit x) ↔ x.ignoranceShown := by
  constructor
  · rintro ⟨_,h,a⟩
    exact h x a
  · intro h
    exact ⟨Filing.ignoranceShown,fun _ a => a,h⟩

theorem ignorance_still_open (x : Filing) (h : x.ignoranceShown) (late : ¬ within x) :
    ∃ allow deny, respectsIgnorance allow ∧ respectsIgnorance deny ∧
      allow x ∧ ¬ deny x ∧ ∃ y, deny y := by
  exact ⟨Filing.ignoranceShown,fun y => y.ignoranceShown ∧ within y,
    fun _ a => a,fun _ a => a.1,h,fun a => late a.2,⟨⟨1,by decide,True⟩,trivial,by unfold within; decide⟩⟩

/- The two episodes end in the same answer. Compare possible
reconstructions restricted to those examples. No day or proof
of ignorance is specified for either litigant. -/
inductive Material where | documentOrProof | witnesses
  deriving DecidableEq
open Material

def episode (litigant : Person) (formal : Bool) (e : Material) :=
  (litigant = «rabbi-levi» ∧ formal = false ∧ e = documentOrProof) ∨
  (litigant = «rebbi-eumachos» ∧ formal = true ∧ e = witnesses)

def compatible (authority : Person) (reopen : Bool → Material → Prop) :=
  authority = «rabbi-yochanan-b-napacha» ∧
  ∀ p b e, episode p b e → reopen b e

theorem cases_confounded (litigant : Person) (formal : Bool) (e : Material)
    (h : episode litigant formal e) :
    (formal = true ↔ litigant = «rebbi-eumachos») ∧
    (formal = false ↔ litigant = «rabbi-levi») ∧
    (e = witnesses ↔ formal = true) := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide

theorem verdict_only (reopen : Bool → Prop) :
    compatible «rabbi-yochanan-b-napacha» (fun b _ => reopen b) ↔ ∀ b, reopen b := by
  constructor
  · intro h b
    cases b
    · exact h.2 «rabbi-levi» false documentOrProof (by simp [episode])
    · exact h.2 «rebbi-eumachos» true witnesses (by simp [episode])
  · exact fun a => ⟨rfl,fun _ b _ _ => a b⟩

theorem second_case_needed (reopen : Bool → Prop) (initial : reopen false) :
    (∀ b e, episode «rabbi-levi» b e → reopen b) ∧
    ((∀ b e, episode «rebbi-eumachos» b e → reopen b) ↔
      compatible «rabbi-yochanan-b-napacha» (fun b _ => reopen b)) := by
  rw [verdict_only]
  have ne : «rabbi-levi» ≠ «rebbi-eumachos» := by decide
  simp [episode, ne, Ne.symm ne, initial, Bool.forall_bool]

theorem examples_do_not_exhaust :
    ∃ rule, compatible «rabbi-yochanan-b-napacha» rule ∧
      ¬ rule true documentOrProof ∧ ¬ rule false witnesses := by
  refine ⟨fun b e => e = witnesses ↔ b = true, ⟨rfl,?_⟩,by decide,by decide⟩
  exact fun p b e h => (cases_confounded p b e h).2.2

end Talmud.LateEvidence
