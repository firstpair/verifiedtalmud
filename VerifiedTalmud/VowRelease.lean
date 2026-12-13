import VerifiedTalmud.Catalog

/-!
# Scope of release

SOURCE: Jerusalem Talmud Nedarim 9:6:1–2, Venice. Rabbi Akiva
extends the release of a single collective vow. The text then
distinguishes a linked enumeration and separately repeated formulas.
The middle-term rule is anonymous. Rabbi Natan distinguishes two
counterfactual answers about the same basket containing benot sheva figs.

MODELING: Use a type for the original scope of a single vow. An
opening is assumed successful. Compare one initial release at a time
in an enumeration indexed from zero. Model only the two answers given
by Rabbi Natan. No dispute with Rabbi Akiva is attributed to him here.
-/

namespace Talmud.VowRelease
open Catalog

variable {α : Type}

def collective (teacher : Person) (opened : α → Prop) (_item : α) : Prop :=
  teacher = «rabbi-akiva» ∧ ∃ x, opened x

theorem earlier_difference (holiday : α → Prop) :
    (∃ day, collective «rabbi-akiva» holiday day ∧ ¬ holiday day) ↔
    (∃ day, holiday day) ∧ (∃ day, ¬ holiday day) := by
  simp only [collective]
  constructor
  · rintro ⟨day, ⟨_, h⟩, k⟩
    exact ⟨h, day, k⟩
  · rintro ⟨h, day, k⟩
    exact ⟨day, ⟨trivial, h⟩, k⟩

theorem identical_scope (opened : α → Prop) :
    (∀ x, collective «rabbi-akiva» opened x ↔ opened x) ↔
    (∀ x, opened x) ∨ (∀ x, ¬ opened x) := by
  constructor
  · intro h
    by_cases e : ∃ x, opened x
    · exact Or.inl fun x => (h x).mp ⟨rfl, e⟩
    · exact Or.inr fun x hx => e ⟨x, hx⟩
  · rintro (h | h) x
    · exact ⟨fun _ => h x, fun hx => ⟨rfl, x, hx⟩⟩
    · exact ⟨fun ⟨_, y, hy⟩ => False.elim (h y hy), fun hx => ⟨rfl, x, hx⟩⟩

def linked (start item : Nat) := start ≤ item

theorem collective_vs_linked (n : Nat) (start : Fin n) :
    (∀ i : Fin n, collective «rabbi-akiva» (fun j => j = start) i ↔
      linked start.val i.val) ↔ start.val = 0 := by
  constructor
  · intro h
    have hn := start.isLt
    have h0 := (h ⟨0, by omega⟩).mp ⟨rfl, start, rfl⟩
    exact Nat.eq_zero_of_le_zero h0
  · intro h i
    exact ⟨fun _ => by unfold linked; omega, fun _ => ⟨rfl, start, rfl⟩⟩

theorem linked_vs_separate (n : Nat) (start : Fin n) :
    (∀ i : Fin n, linked start.val i.val ↔ start = i) ↔ start.val + 1 = n := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    have he := (h ⟨start.val + 1, by omega⟩).mp (Nat.le_succ _)
    have := congrArg Fin.val he
    simp at this
  · intro h i
    unfold linked
    rw [Fin.ext_iff]
    omega

theorem distinguish_all (n : Nat) (start : Fin n) :
    ((∃ i : Fin n, collective «rabbi-akiva» (fun j => j = start) i ∧
       ¬ linked start.val i.val) ∧
     (∃ j : Fin n, linked start.val j.val ∧ start ≠ j)) ↔
      0 < start.val ∧ start.val + 1 < n := by
  constructor
  · rintro ⟨⟨i, _, hi⟩, j, hj, hne⟩
    unfold linked at hi hj
    rw [Ne, Fin.ext_iff] at hne
    omega
  · rintro ⟨h,k⟩
    refine ⟨⟨⟨0, by omega⟩, ⟨rfl, start, rfl⟩, ?_⟩, ⟨⟨start.val+1,k⟩, Nat.le_succ _, ?_⟩⟩
    · exact Nat.not_le.mpr h
    · simp [Fin.ext_iff]

inductive Answer where
  | noVow | omitVariety
  deriving DecidableEq

def basket (teacher : Person) (special : α → Prop) (answer : Answer) (item : α) : Prop :=
  teacher = «rabbi-natan-habavli» ∧ (answer = .noVow ∨ special item)

theorem answer_matters (special : α → Prop) (item : α) :
    (basket «rabbi-natan-habavli» special .noVow item ∧
      ¬ basket «rabbi-natan-habavli» special .omitVariety item) ↔ ¬ special item := by
  simp [basket]

theorem recover_answer (special : α → Prop) (a b : Answer) :
    (∀ i, basket «rabbi-natan-habavli» special a i ↔
      basket «rabbi-natan-habavli» special b i) ↔ a = b ∨ ∀ i, special i := by
  cases a <;> cases b <;> simp [basket]

theorem partial_release (special : α → Prop) (a : Answer) :
    ((∃ i, basket «rabbi-natan-habavli» special a i) ∧
     (∃ j, ¬ basket «rabbi-natan-habavli» special a j)) ↔
    a = .omitVariety ∧ (∃ i, special i) ∧ (∃ j, ¬ special j) := by
  cases a <;> simp [basket]

theorem compare_scope (special : α → Prop) (present : ∃ x, special x) (a : Answer) :
    (∀ i, collective «rabbi-akiva» special i ↔
      basket «rabbi-natan-habavli» special a i) ↔ a = .noVow ∨ ∀ i, special i := by
  cases a <;> simp [collective, basket, present]

end Talmud.VowRelease
