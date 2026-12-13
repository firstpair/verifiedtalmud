import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 2:3:3. Yohanan’s three-person enclosure illustrates uncertainty over the return recipient.
MODEL: Count remaining candidates after exclusions, testing identifiability only.
-/
namespace Talmud.CandidateOwners
open Catalog

def identified (v : Person) (n excluded : Nat) :=
  v=«rabbi-yochanan-b-napacha» ∧ n-excluded=1

theorem eliminations (n k : Nat) :
    identified «rabbi-yochanan-b-napacha» n k ↔ n=k+1 := by
  simp [identified]; omega

theorem triple (k : Nat) :
    identified «rabbi-yochanan-b-napacha» 3 k ↔ k=2 := by
  rw [eliminations]; omega

theorem refinement (n k a : Nat) :
    identified «rabbi-yochanan-b-napacha» (n+a) (k+a) ↔
      identified «rabbi-yochanan-b-napacha» n k := by
  rw [eliminations,eliminations]; omega

end Talmud.CandidateOwners
