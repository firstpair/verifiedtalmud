import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 15a:6-7. Shmuel’s reading permits one priest among ten while Rav Huna son of Rav Natan challenges with five.
MODEL: Treat priest requirements as minima, allowing priests in unrestricted seats. The second is a proposed reading left difficult, not a settled law.
-/
namespace Talmud.ValuationPriestChallenge
open Catalog

def test (v : Person) (p i : Nat) := p+i=10 ∧ (v=«shmuel-(amora)» ∧ 1≤p ∨ v=«rav-huna-b-rav-natan» ∧ 5≤p)

theorem criterion (p i : Nat) (h : test «shmuel-(amora)» p i) :
    ¬test «rav-huna-b-rav-natan» p i ↔ 6≤i ∧ i≤9 := by
  simp [test,«shmuel-(amora)»,«rav-huna-b-rav-natan»] at * <;> grind

theorem boundary (p i k : Nat) (h : test «shmuel-(amora)» p i) :
    test «rav-huna-b-rav-natan» (p+k) (i-k) ↔ 5-p≤k ∧ k≤i := by
  simp [test,«shmuel-(amora)»,«rav-huna-b-rav-natan»] at * <;> grind

end Talmud.ValuationPriestChallenge
