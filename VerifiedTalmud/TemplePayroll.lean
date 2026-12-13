import VerifiedTalmud.Catalog

namespace Talmud.TemplePayroll
open Catalog
set_option autoImplicit false

/-! Distinguish the profession from the purpose of its work.
Only the seven gates and the inner pair are assigned categorically.
No funding conclusion for the other four follows from counting. -/
inductive Job where | inspect | teach | proofread | gate | partition
def reporter : Job → Option Person
  | .inspect => some «rabbi-yitzhak-b-redifa»
  | .teach => some «rav-giddel»
  | .proofread => some «rabbah-bar-bar-chanah»
  | .gate => none
  | .partition => none

def weaving (j : Job) := j = .gate ∨ j = .partition
def chamber (j : Job) := j ≠ .partition

/-- Limit the source test to the three wage reports with individual
transmitters, distinct from the subsequent dispute over weaving. -/
def teacher : Job → Option Person
  | .inspect => some «rabbi-ammi»
  | .teach => some «rav»
  | .proofread => some «rabbi-yochanan-b-napacha»
  | _ => none

theorem report_chain (j : Job) :
    teacher j = some «rabbi-ammi» ↔ reporter j = some «rabbi-yitzhak-b-redifa» := by
  cases j <;> simp [teacher,reporter] <;> decide

theorem common_pay (j : Job) (h : ¬weaving j) : chamber j :=
  fun e => h (Or.inr e)

theorem source_not_wage :
    ¬∃ f : Prop → Option Person, ∀ j, ¬weaving j → f (chamber j) = reporter j := by
  rintro ⟨f,h⟩
  have a := h .inspect (by simp [weaving])
  have b := h .teach (by simp [weaving])
  simp [chamber] at a b
  exact (by decide : reporter .inspect ≠ reporter .teach) (a.symm.trans b)

theorem no_profession_rule :
    ¬∃ f : Prop → Prop, ∀ j, f (weaving j) ↔ chamber j := by
  rintro ⟨f,h⟩
  have a := h .gate
  have b := h .partition
  simp [weaving,chamber] at a b
  contradiction

theorem range (n : Nat) :
    (∃ k, k ≤ 4 ∧ n = 7+k) ↔ 7 ≤ n ∧ n ≤ 13-2 := by
  constructor
  · rintro ⟨k,h,e⟩
    omega
  · intro h
    exact ⟨n-7,by omega⟩

theorem majority (x y : Nat) (all : x+y = 13) (gates : 7 ≤ x) :
    y < x := by omega

end Talmud.TemplePayroll
