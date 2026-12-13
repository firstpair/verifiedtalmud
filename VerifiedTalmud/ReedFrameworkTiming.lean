import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 33b:7. Rav Aha son of Rava distinguishes establishing the reed framework first from affixing before establishment.
MODEL: Index installation i, cutting c and placement p as separate ordered events. Compare the two explicit orders only, treating intermediate installation as unclassified.
-/
namespace Talmud.ReedFrameworkTiming
open Catalog

def test (v : Person) (u : Prop) (i c p : Nat) := v=«rav-aha-b-rava» ∧ (c<p ∧ ((u ∧ i<c) ∨ (¬u ∧ p<i)))

theorem criterion (i c p : Nat) (h : c<p) :
    ¬test «rav-aha-b-rava» True i c p ∧ ¬test «rav-aha-b-rava» False i c p ↔ c≤i ∧ i≤p := by
  simp [test] at * <;> grind

theorem boundary (i c p k : Nat) (h : test «rav-aha-b-rava» True i c p) :
    test «rav-aha-b-rava» False (i+k) c p ↔ p-i<k := by
  simp [test] at * <;> omega

end Talmud.ReedFrameworkTiming
