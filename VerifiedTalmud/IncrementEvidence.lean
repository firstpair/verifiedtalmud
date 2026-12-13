import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 37b:7-8. The fifteenth, sixteenth and seventeenth are tested by analogy with Rav and Shmuel on a recurring monthly increment.
MODEL: Assume an uninterrupted unit progression with valid dates. Count observations or completed transitions within it. No inference for irregular records or calendar rollover.
-/
namespace Talmud.IncrementEvidence
open Catalog

def settled (v : Person) (n : Nat) :=
  3 ≤ if v=«rav» then n else n-1

theorem critical (n : Nat) :
    ¬(settled «rav» n ↔ settled «shmuel-(amora)» n) ↔ n=3 := by
  simp [settled,«rav»,«shmuel-(amora)»]; omega

theorem overlap (m n : Nat) (h : 0<m) (k : 0<n) (a : ¬settled «rav» m) (b : ¬settled «rav» n) :
    ¬settled «shmuel-(amora)» (m+n-1) ∧ (settled «rav» (m+n-1) ↔ m=2 ∧ n=2) := by
  simp [settled,«rav»,«shmuel-(amora)»] at *; omega

end Talmud.IncrementEvidence
