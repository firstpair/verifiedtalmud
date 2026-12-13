import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 12a:11. One of Rav and Shmuel explains the court, garden and palace as successive attempts to seat everyone.
MODEL: Do not resolve which speaker gives this reading. Model the successive capacities separately with no cumulative seating.
-/
namespace Talmud.FeastCapacitySequence
open Catalog

def test (v w : Person) (c g p j : Nat) := v=«rav» ∧ w=«shmuel-(amora)» ∧ (c<j ∧ g<j ∧ j≤p)

theorem criterion (c g p : Nat) :
    (∃ j : Nat, test «rav» «shmuel-(amora)» c g p j) ↔ max c g < p := by
  simp [test] <;> constructor
  · rintro ⟨j,h⟩
    omega
  · intro h
    exact ⟨p, by omega⟩

theorem boundary (c g p j k : Nat) (h : test «rav» «shmuel-(amora)» c g p j) :
    test «rav» «shmuel-(amora)» c g p (j+k) ↔ k≤p-j := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.FeastCapacitySequence
