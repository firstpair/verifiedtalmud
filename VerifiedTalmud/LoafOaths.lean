import VerifiedTalmud.Catalog

namespace Talmud.LoafOaths
open Catalog

/- SOURCE: Jerusalem Nedarim 2:3:2. Abime and his brother Hefa
give opposite counts in two tests. The first test increases
the set from one loaf to five and eats the first. The second
decreases it from five to one and eats all. Rabbi Yose favors
Hefa in the first and his brother in the second.

TEXT: the Hebrew prints שאוכל where the English supplies the
negative. Preserve the explicit answers separately. The model
below tests a negative reading and Hefa's stated explanation
about four versus five. It is not a textual emendation. -/
inductive Test where | ascending | descending
  deriving DecidableEq
open Test

def answers (p : Person) (t : Test) (count : Nat) :=
  (p = «hefa-brother-of-abime» ∧ count = if t = ascending then 1 else 5) ∨
  (p = «abime-the-brother-of-hefa» ∧ count = if t = ascending then 5 else 1)

theorem combined_choice (p : Person) (t : Test) (n : Nat) (h : answers p t n) :
    (p = if t = ascending then «hefa-brother-of-abime» else «abime-the-brother-of-hefa») ↔
      n = 1 := by
  have ne : «hefa-brother-of-abime» ≠ «abime-the-brother-of-hefa» := by decide
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases t <;> simp [ne,Ne.symm ne]

theorem no_single_source :
    ¬ ∃ p, ∀ t, answers p t 1 := by
  rintro ⟨p,h⟩
  have a : p = «hefa-brother-of-abime» := (combined_choice p ascending 1 (h _) ).mpr rfl
  have b : p = «abime-the-brother-of-hefa» := (combined_choice p descending 1 (h _)).mpr rfl
  exact (by decide : «hefa-brother-of-abime» ≠ «abime-the-brother-of-hefa») (a.symm.trans b)

/- MODELING: oath number i, indexed from zero, concerns the
first k loaves. It adds a prohibition if there is a quantity
that reaches k without reaching any earlier threshold. -/
def fresh (k : Nat → Nat) (i : Nat) :=
  ∃ eaten, k i ≤ eaten ∧ ∀ j, j < i → eaten < k j

theorem strict_record (k : Nat → Nat) (i : Nat) :
    fresh k i ↔ ∀ j, j < i → k i < k j := by
  constructor
  · rintro ⟨n,h,a⟩ j hj
    exact Nat.lt_of_le_of_lt h (a j hj)
  · exact fun a => ⟨k i,Nat.le_refl _,a⟩

def amount (n : Nat) (t : Test) (i : Nat) :=
  if t = ascending then i+1 else n-i

theorem effect (n i : Nat) (t : Test) (hi : i < n) :
    fresh (amount n t) i ↔ t = descending ∨ i = 0 := by
  rw [strict_record]
  cases t <;> simp [amount]
  · constructor
    · intro h
      by_cases hn : i = 0
      · exact hn
      have := h 0 (by omega)
      omega
    · intro h j hj
      omega
  · intro j hj
    omega

def counted (n eaten : Nat) (t : Test) (i : Nat) :=
  i < n ∧ fresh (amount n t) i ∧ amount n t i ≤ eaten

theorem descending_tail (n eaten i : Nat) :
    counted n eaten descending i ↔ n - eaten ≤ i ∧ i < n := by
  by_cases h : i < n
  · simp [counted,h,(effect n i descending h).mpr (Or.inl rfl),amount]
    omega
  · simp [counted,h]

theorem increasing_first (n eaten i : Nat) :
    counted n eaten ascending i ↔ i = 0 ∧ 0 < n ∧ 0 < eaten := by
  by_cases h : i < n
  · rw [counted,effect n i ascending h]
    simp [amount]
    omega
  · unfold counted
    omega

theorem hefa_tests (t : Test) (n : Nat) (h : answers «hefa-brother-of-abime» t n) :
    ∀ i, counted 5 (if t = ascending then 1 else 5) t i ↔ i < n := by
  have ne : «hefa-brother-of-abime» ≠ «abime-the-brother-of-hefa» := by decide
  cases t <;> simp [answers,ne] at h
  · intro i
    rw [increasing_first]
    simp
    omega
  · intro i
    rw [descending_tail]
    simp [h]

end Talmud.LoafOaths
