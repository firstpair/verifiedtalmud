import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 93b:12. Ulla tests distance by inability to enter by the relevant time.
MODEL: Take the English reading of the deadline as the earliest time and model constant travel duration after departure. Exclude independent impediments.
-/
namespace Talmud.DistantEntryDeadline
open Catalog

def test (v : Person) (d t h : Nat) := v=«ulla» ∧ (h<d+t)

theorem criterion (d t h : Nat) (q : d≤h) :
    test «ulla» d t h ↔ h-d<t := by
  simp [test] at * <;> omega

theorem boundary (d t h k : Nat) (q : ¬test «ulla» d t h) :
    test «ulla» (d+k) t h ↔ h-(d+t)<k := by
  simp [test] at * <;> omega

end Talmud.DistantEntryDeadline
