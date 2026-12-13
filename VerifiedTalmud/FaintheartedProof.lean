import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 8:9:1-3. The discussion links Rabbi Akiva’s reading to self-evident distress and Rabbi Yose the Galilean’s to a need for proof.
MODEL: Compare the burden of supporting these claims alone.
-/
namespace Talmud.FaintheartedProof
open Catalog

def test (v : Person) (seen proved : Prop) := (v=«rabbi-akiva» ∧ seen) ∨ (v=«rabbi-yose-hagelili» ∧ proved)

theorem separate (s p : Prop) :
    (test «rabbi-akiva» s p ∧ ¬test «rabbi-yose-hagelili» s p) ↔ s ∧ ¬p := by
  simp [test,«rabbi-akiva»,«rabbi-yose-hagelili»] at * <;> grind

theorem joint (s p : Prop) :
    (test «rabbi-akiva» s p ↔ test «rabbi-yose-hagelili» s p) ↔ (s ↔ p) := by
  simp [test,«rabbi-akiva»,«rabbi-yose-hagelili»] at * <;> grind

end Talmud.FaintheartedProof
