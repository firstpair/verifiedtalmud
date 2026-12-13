import VerifiedTalmud.Catalog
/-! 2:3:4. CONDITION Three documents from three people. Represent the holders of the three selected documents by identifiers. -/
namespace Talmud.SampleDocuments
open Catalog

def qualifies (p : Person) (a b c : Nat) :=
  p = «rebbi-yose-b-rebbu-abun» ∧ ([a,b,c] : List Nat).Nodup

theorem exactly (x y z : Nat) :
    qualifies «rebbi-yose-b-rebbu-abun» x y z ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  simp [qualifies,and_assoc]

theorem rotate (x y z : Nat) : qualifies «rebbi-yose-b-rebbu-abun» x y z ↔ qualifies «rebbi-yose-b-rebbu-abun» z x y := by
  rw [exactly,exactly]; grind

theorem pigeonhole (x y z a b : Nat)
    (h : x = a ∨ x = b) (k : y = a ∨ y = b) (l : z = a ∨ z = b) :
    ¬qualifies «rebbi-yose-b-rebbu-abun» x y z := by
  rw [exactly]; grind

end Talmud.SampleDocuments
