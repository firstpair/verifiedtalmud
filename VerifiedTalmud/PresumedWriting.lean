import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 40a:4. Rava's dilemma about recording a symbolic acquisition, resolved at :5.
MODEL: No explicit directive. A court requires three and ordinary writing needs either a court basis or presumed authority.
-/
namespace Talmud.PresumedWriting
open Catalog

def explains (v : Person) (n : Nat) (court implied : Prop) :=
  v=«rava» ∧ (court → 3≤n) ∧ (court ∨ implied)

theorem two (c i : Prop) :
    explains «rava» 2 c i ↔ ¬c ∧ i := by
  simp [explains]; grind

theorem limit (n : Nat) :
    (∀ c i, explains «rava» n c i → i) ↔ n<3 := by
  constructor
  · intro h; by_cases k : 3≤n
    · exact False.elim (h True False ⟨rfl,fun _ => k,Or.inl trivial⟩)
    · omega
  · intro k c i h; unfold explains at h; grind

end Talmud.PresumedWriting
