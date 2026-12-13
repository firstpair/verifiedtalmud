import VerifiedTalmud.Catalog

/-!
Sanhedrin 39b:10–13. Ahab's question and the answer in Rabbi Yitzhak's
reading. The Egyptian householder in the case of Joseph is identified
as Potiphar from the context of Genesis 39. This is an editorial link.
No claim about a person's actual character is decided by Lean.
-/
namespace Talmud.Obadiah
open Catalog

structure Case where
  fears : Person → Bool
  fit : Person → Bool
  blessed : Person → Bool

def evidence (c : Case) :=
  c.blessed laban = true ∧ c.blessed potiphar = true ∧ c.blessed ahab = false

def sufficient (c : Case) (steward master : Person) :=
  c.fears steward = true → c.blessed master = true

def qualified (c : Case) (steward master : Person) :=
  c.fears steward = true → c.fit master = true → c.blessed master = true

def reply (c : Case) := c.fears obadiah = true ∧ c.fit ahab = false

theorem two_examples (c : Case) (h : evidence c) :
    sufficient c jacob laban ∧ sufficient c joseph potiphar :=
  ⟨fun _ => h.1,fun _ => h.2.1⟩

theorem premise_for_suspicion (c : Case) (h : evidence c) :
    sufficient c obadiah ahab ↔ c.fears obadiah = false := by
  simp [sufficient,h.2.2]

theorem qualification (c : Case) (h : evidence c) :
    qualified c obadiah ahab ↔ c.fears obadiah = false ∨ c.fit ahab = false := by
  unfold qualified
  rw [h.2.2]
  cases c.fears obadiah <;> cases c.fit ahab <;> simp

theorem what_reply_changes (c : Case) (h : evidence c) (f : c.fears obadiah = true) :
    qualified c obadiah ahab ↔ c.fit ahab = false := by
  simp [qualification c h,f]

def exampleCase (b : Bool) : Case where
  fears p := if p = obadiah then b else true
  fit p := decide (p ≠ ahab)
  blessed p := decide (p ≠ ahab)

theorem both_possibilities (b : Bool) :
    ∃ c, evidence c ∧ sufficient c jacob laban ∧ sufficient c joseph potiphar ∧
      qualified c obadiah ahab ∧ c.fears obadiah = b := by
  have h : evidence (exampleCase b) := by
    simp [evidence,exampleCase,show laban ≠ ahab by decide,show potiphar ≠ ahab by decide]
  exact ⟨exampleCase b,h,(two_examples _ h).1,(two_examples _ h).2,
    (qualification _ h).mpr (.inr rfl),by simp [exampleCase]⟩

theorem counterexample :
    ∃ c, evidence c ∧ reply c ∧ sufficient c jacob laban ∧ sufficient c joseph potiphar ∧
      ¬ sufficient c obadiah ahab := by
  obtain ⟨c,h,l,p,q,f⟩ := both_possibilities true
  exact ⟨c,h,⟨f,(what_reply_changes _ h f).mp q⟩,l,p,
    fun a => Bool.false_ne_true (h.2.2.symm.trans (a f))⟩

/- 39b:13. Compare the arithmetic content of two explanations.
   The analogy with Jacob gives a division into two nonempty groups.
   The separate upper bound is supplied by Rabbi Abbahu. -/
def splitAccount (speaker subject : Person) (x y : Nat) :=
  subject = obadiah ∧ x + y = 100 ∧
   ((speaker = «rabbi-elazar-b-pedat» ∧ 0 < x ∧ 0 < y) ∨
    (speaker = «rabbi-abahu» ∧ x ≤ 50 ∧ y ≤ 50))

theorem saturation (k x y : Nat) (total : x + y = 2*k) :
    (x ≤ k ∧ y ≤ k) ↔ x = k ∧ y = k := by omega

theorem abbahu_unique (x y : Nat) :
    splitAccount «rabbi-abahu» obadiah x y ↔ x = 50 ∧ y = 50 := by
  simp [splitAccount,show «rabbi-abahu» ≠ «rabbi-elazar-b-pedat» by decide]
  omega

theorem compare (x y : Nat) (h : splitAccount «rabbi-abahu» obadiah x y) :
    splitAccount «rabbi-elazar-b-pedat» obadiah x y := by
  obtain ⟨rfl,rfl⟩ := (abbahu_unique _ _).mp h
  exact ⟨rfl,rfl,.inl ⟨rfl,by decide,by decide⟩⟩

theorem unequal_allowed (x y : Nat) :
    (splitAccount «rabbi-elazar-b-pedat» obadiah x y ∧
      ¬ splitAccount «rabbi-abahu» obadiah x y) ↔
    x + y = 100 ∧ 0 < x ∧ 0 < y ∧ x ≠ y := by
  rw [abbahu_unique]
  simp [splitAccount,show «rabbi-elazar-b-pedat» ≠ «rabbi-abahu» by decide]
  omega
end Talmud.Obadiah
