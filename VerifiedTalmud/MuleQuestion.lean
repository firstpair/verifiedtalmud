import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 2:1:5. Abba bar Mamal asks about the mule. The discussion distinguishes the settled question of full damages from possible half damages.
MODEL: For the unusual case test the remaining alternatives of zero and half after excluding full damages. Use doubled units and leave liability undecided.
-/
namespace Talmud.MuleQuestion
open Catalog

def test (v : Person) (loss doubled : Nat) := v=«rebbi-abba-b-rebbi-mamal» ∧ (doubled=0 ∨ doubled=loss)

theorem criterion (l d : Nat) (h : test «rebbi-abba-b-rebbi-mamal» l d) (k : 0<l) :
    d<2*l ∧ (d>0 → d=l) := by
  simp [test] at * <;> grind

theorem boundary  (l : Nat) :
    (∀ a b, test «rebbi-abba-b-rebbi-mamal» l a → test «rebbi-abba-b-rebbi-mamal» l b → a=b) ↔ l=0 := by
  constructor
  · intro h
    exact (h 0 l ⟨rfl,by simp⟩ ⟨rfl,by simp⟩).symm
  · intro x a b h k
    simp [test] at * <;> omega

end Talmud.MuleQuestion
