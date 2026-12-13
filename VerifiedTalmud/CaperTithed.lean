import VerifiedTalmud.Catalog

namespace Talmud.CaperTithed
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 4:4:1.
MODELING: The Hebrew enumerates three caper products for Eliezer. The abbreviated English misses part of this list. Model volumes entering the tithe base in common units, not the amount ultimately payable. -/

def basis (p : Person) (shoots berries covers total : Nat) :=
  (p = Person.eliezer ∧ total = shoots+berries+covers) ∨
  (p = Person.akiva ∧ total = berries)

theorem recover (s b c e a : Nat) (h : basis Person.eliezer s b c e)
    (k : basis Person.akiva s b c a) : a = b ∧ e-a = s+c ∧ a ≤ e := by
  have ne : Person.eliezer ≠ Person.akiva := by decide
  simp [basis,ne,Ne.symm ne] at h k
  omega

theorem coincidence (s b c : Nat) :
    (∃ x, basis Person.eliezer s b c x ∧ basis Person.akiva s b c x) ↔ s = 0 ∧ c = 0 := by
  have ne : Person.eliezer ≠ Person.akiva := by decide
  simp [basis,ne,Ne.symm ne]
  omega

theorem unidentified (a e : Nat) (h : a < e) :
    ∃ x y, x ≠ y ∧ basis Person.eliezer x a y e ∧ basis Person.eliezer y a x e ∧
      basis Person.akiva x a y a ∧ basis Person.akiva y a x a := by
  refine ⟨0,e-a,by omega,Or.inl ⟨rfl,by omega⟩,Or.inl ⟨rfl,by omega⟩,
    Or.inr ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩

end Talmud.CaperTithed
