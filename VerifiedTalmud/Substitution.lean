import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 9a:14–21 and 9b:1–10. Rabbi Shimon's simultaneous
one-for-one requirement has two readings for repeated substitution.
MODELING: Test legal effect only. A plan lists the sizes of successive
attempts against a single unchanged original. A successful plan means
that every stage has effect. This is not permission to substitute.
An empty plan is vacuously complete. The two readings of Rabbi Avin's
question then relax the fixed-object assumption. Both end unresolved.
-/

namespace Talmud.Substitution
open Catalog

def plan (interpreter teacher : Person) (stages : List Nat) :=
  teacher = «shimon-bar-yochai» ∧ (∀ k ∈ stages, k = 1) ∧
  (interpreter = «rabbi-shimon-b-lakish» ∨
   (interpreter = «rabbi-yochanan-b-napacha» ∧ stages.length ≤ 1))

theorem exact_count (p : Person) (stages : List Nat)
    (h : plan p «shimon-bar-yochai» stages) : stages.sum = stages.length := by
  have all := h.2.1
  clear h
  induction stages with
  | nil => rfl
  | cons x xs ih =>
    have hx := all x (by simp)
    have ht := ih (fun k hk => all k (by simp [hk]))
    simp [hx,ht,Nat.add_comm]

theorem divergence (xs : List Nat) :
    (plan «rabbi-shimon-b-lakish» «shimon-bar-yochai» xs ∧
     ¬ plan «rabbi-yochanan-b-napacha» «shimon-bar-yochai» xs) ↔
    (∀ k ∈ xs, k = 1) ∧ xs.length ≥ 2 := by
  simp [plan, «rabbi-shimon-b-lakish», «rabbi-yochanan-b-napacha»]
  grind

theorem composes (xs ys : List Nat) :
    plan «rabbi-shimon-b-lakish» «shimon-bar-yochai» (xs ++ ys) ↔
    plan «rabbi-shimon-b-lakish» «shimon-bar-yochai» xs ∧
    plan «rabbi-shimon-b-lakish» «shimon-bar-yochai» ys := by
  simp [plan, List.mem_append]
  grind

theorem noncomposition (xs ys : List Nat)
    (x : plan «rabbi-yochanan-b-napacha» «shimon-bar-yochai» xs)
    (y : plan «rabbi-yochanan-b-napacha» «shimon-bar-yochai» ys) :
    plan «rabbi-yochanan-b-napacha» «shimon-bar-yochai» (xs ++ ys) ↔
      xs = [] ∨ ys = [] := by
  simp [plan, «rabbi-shimon-b-lakish», «rabbi-yochanan-b-napacha»] at x y ⊢
  cases xs <;> cases ys <;> simp_all <;> omega

theorem one_hundred :
    plan «rabbi-shimon-b-lakish» «shimon-bar-yochai» (List.replicate 100 1) ∧
    ¬ plan «rabbi-shimon-b-lakish» «shimon-bar-yochai» [100] ∧
    ¬ plan «rabbi-yochanan-b-napacha» «shimon-bar-yochai» (List.replicate 100 1) := by
  simp [plan, «rabbi-shimon-b-lakish», «rabbi-yochanan-b-napacha»]

/-- The flags in a candidate answer refer to changed body and changed
kind of sanctity respectively. Test the negative first branch of 9b:4,8.
The names below mark the no-repeat rule, not answers to the new questions. -/
def premise (reader teacher : Person) (answer : Bool → Bool → Prop) :=
  reader = «rabbi-yochanan-b-napacha» ∧ teacher = «shimon-bar-yochai» ∧
  ¬ answer false false ∧ ¬ answer true false

theorem versions_independent (x y : Prop) :
    ∃ f, premise «rabbi-yochanan-b-napacha» «shimon-bar-yochai» f ∧
      (f true true ↔ x) ∧ (f false true ↔ y) := by
  refine ⟨fun b s => s = true ∧ (if b then x else y), ?_⟩
  simp [premise]

theorem extra_assumption (f : Bool → Bool → Prop)
    (p : premise «rabbi-yochanan-b-napacha» «shimon-bar-yochai» f) :
    (f true true ↔ f false true) ↔ ∀ s, f true s ↔ f false s := by
  simp [Bool.forall_bool, p.2.2.1, p.2.2.2]

theorem monotone_gap :
    ∃ f, premise «rabbi-yochanan-b-napacha» «shimon-bar-yochai» f ∧
      (∀ s, f false s → f true s) ∧ f true true ∧ ¬ f false true := by
  refine ⟨fun b s => b = true ∧ s = true, ?_⟩
  simp [premise]

end Talmud.Substitution
