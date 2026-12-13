import VerifiedTalmud.Catalog

/-! SOURCE: Yoma 9a:4–5. Jerusalem Yoma 1:1:19 gives other totals.
MODELING: Treat tenures as nonoverlapping and exhaustive. The optional
fourth subtraction follows the two totals in the base English. Work
in equal subdivisions of a year, not a historical lunar calendar.
The aggregate forces some short terms. It cannot determine every one. -/
namespace Talmud.PriestTerms
open Catalog

def trio (years : Person → Nat) :=
  years «shimon-hatzaddik» = 40 ∧ years «yochanan-the-high-priest» = 80 ∧
  years «yishmael-ben-pavi» = 10

def deducted (years : Person → Nat) (four : Bool) :=
  years «shimon-hatzaddik» + years «yochanan-the-high-priest» +
  years «yishmael-ben-pavi» + if four then years «rabbi-elazar-b-charsum» else 0

def removed (four : Bool) : Nat := if four then 4 else 3
def balance (four : Bool) : Nat := if four then 279 else 290

theorem three_terms (years : Person → Nat)
    (s : years «shimon-hatzaddik» = 40) (y : years «yochanan-the-high-priest» = 80)
    (i : years «yishmael-ben-pavi» = 10) :
    deducted years false + balance false = 420 := by simp [deducted,balance,s,y,i]

theorem fourth_term (years : Person → Nat) (h : trio years) :
    deducted years true + balance true = 420 ↔ years «rabbi-elazar-b-charsum» = 11 := by
  obtain ⟨s,y,i⟩ := h
  simp [deducted,balance,s,y,i]
  omega

theorem remainder (years : Person → Nat) (h : trio years) (four : Bool)
    (opt : four = true → years «rabbi-elazar-b-charsum» = 11) (r : Nat) :
    deducted years four + r = 420 ↔ r = balance four := by
  have fixed : deducted years four + balance four = 420 := by
    cases four
    · exact three_terms years h.1 h.2.1 h.2.2
    · exact (fourth_term years h).mpr (opt rfl)
  omega

theorem deficit (four : Bool) (total : Nat) (many : 300 < total) :
    balance four + (if four then 18 else 8) ≤ total - removed four := by
  cases four <;> simp [removed,balance] <;> omega

/-- Count terms strictly shorter than a full year. -/
def short (unit : Nat) (terms : List Nat) := (terms.filter (· < unit)).length

private theorem lower (unit : Nat) (terms : List Nat) :
    terms.length * unit ≤ terms.sum + short unit terms * unit := by
  induction terms with
  | nil => simp
  | cons x xs ih =>
    unfold short at *
    by_cases h : x < unit
    · simp [List.filter,h,Nat.add_mul]
      omega
    · simp [List.filter,h,Nat.add_mul]
      omega

theorem minimum_short (four : Bool) (unit : Nat) (hu : 0 < unit)
    (terms : List Nat) (count : 300 < terms.length + removed four)
    (sum : terms.sum = balance four * unit) :
    (if four then 18 else 8) ≤ short unit terms := by
  have lo := lower unit terms
  rw [sum, ← Nat.add_mul] at lo
  have upper := Nat.le_of_mul_le_mul_right lo hu
  have d := deficit four _ count
  omega

theorem at_least_one (four : Bool) (unit : Nat) (hu : 0 < unit)
    (terms : List Nat) (count : 300 < terms.length + removed four)
    (sum : terms.sum = balance four * unit) : ∃ t ∈ terms, t < unit := by
  have bound := minimum_short four unit hu terms count sum
  unfold short at bound
  have h : (terms.filter (· < unit)).length > 0 := by
    have lo : 0 < (if four then 18 else 8 : Nat) := by cases four <;> decide
    exact Nat.lt_of_lt_of_le lo bound
  obtain ⟨t,ht⟩ := List.exists_mem_of_length_pos h
  exact ⟨t,(List.mem_filter.mp ht).1,of_decide_eq_true (List.mem_filter.mp ht).2⟩

/-- A hypothetical schedule with positive terms in twelfths of a year.
The statement is existential for each of the two transmitted totals. -/
theorem aggregate_limit (four : Bool) :
    ∃ terms : List Nat, terms.length + removed four = 301 ∧
      terms.sum = balance four * 12 ∧ (∀ t ∈ terms, 0 < t) ∧ 12 ∈ terms := by
  cases four
  · refine ⟨List.replicate 202 12 ++ List.replicate 96 11,?_⟩
    simp only [List.length_append,List.length_replicate,List.sum_append,
      List.sum_replicate_nat,List.mem_append,List.mem_replicate]
    simp [removed,balance]
  · refine ⟨List.replicate 81 12 ++ List.replicate 216 11,?_⟩
    simp only [List.length_append,List.length_replicate,List.sum_append,
      List.sum_replicate_nat,List.mem_append,List.mem_replicate]
    simp [removed,balance]

theorem first_temple (terms : List Nat) (size : terms.length = 18)
    (years : terms.sum = 410) : ∃ t ∈ terms, 23 ≤ t := by
  apply Classical.byContradiction
  intro no
  have small : ∀ t ∈ terms, t ≤ 22 := fun t h => by
    have ht : ¬23 ≤ t := fun k => no ⟨t,h,k⟩
    omega
  have bound : terms.sum ≤ terms.length * 22 := by
    clear size years no
    induction terms with
    | nil => simp
    | cons x xs ih =>
      simp at small
      have := ih small.2
      simp [Nat.add_mul]
      omega
  omega

def western (n : Nat) := n = 80 ∨ n = 81 ∨ n = 82 ∨ n = 83 ∨ n = 84 ∨ n = 85

theorem western_range (n : Nat) : western n ↔ 80 ≤ n ∧ n ≤ 85 := by
  unfold western
  omega

theorem incompatible_counts (n m : Nat) (w : western n) (e : 300 < m) :
    n + 216 ≤ m := by
  rw [western_range] at w
  omega

theorem western_remainder (years : Person → Nat) (s : years «shimon-hatzaddik» = 40)
    (total n : Nat) (w : western n) (h : 420 = years «shimon-hatzaddik» + total) :
    4 * (n - 1) < total ∧ total < 5 * (n - 1) := by
  rw [western_range] at w
  omega

end Talmud.PriestTerms
