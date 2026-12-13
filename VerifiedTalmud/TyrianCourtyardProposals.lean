import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 47b:4-5. Rabbi Shimon invokes safe storage and Rabbi Akiva exempts the courtyard where different residents open and lock it.
MODEL: Compare positive evidence for liability under the first test with exclusion by the second. Do not take absence of the exclusion as a full positive ruling.
-/
namespace Talmud.TyrianCourtyardProposals
open Catalog

def test (v : Person) (g : Prop) (a b : Nat) := v=«shimon-bar-yochai» ∧ g ∨ v=«rabbi-akiva» ∧ a≠b

theorem criterion (g : Prop) (a b : Nat) :
    test «shimon-bar-yochai» g a b ∧ test «rabbi-akiva» g a b ↔ g ∧ a≠b := by
  simp [test,«shimon-bar-yochai»,«rabbi-akiva»] at * <;> grind

theorem boundary (g : Prop) (a b c : Nat) (h : test «shimon-bar-yochai» g a b) (q : test «rabbi-akiva» g a b) :
    test «shimon-bar-yochai» g a c ∧ (test «rabbi-akiva» g a c ∨ test «rabbi-akiva» g c b) := by
  simp [test,«shimon-bar-yochai»,«rabbi-akiva»] at * <;> grind

end Talmud.TyrianCourtyardProposals
