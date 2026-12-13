import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 100b:11-12. The possibility of both fathers mourning the child challenges reading the separation as the first father’s death.
MODEL: Compare death dates with remarriage and birth. Acute mourning by the first father requires survival beyond the child. Ignore any separate collection of bones.
-/
namespace Talmud.FatherMourningTimeline
open Catalog

def test (f r b c : Nat) := r≤b ∧ b≤c ∧ c<f

theorem criterion (f r b c : Nat) (h : test f r b c) :
    r<f ∧ f-r=(b-r)+(c-b)+(f-c) := by
  simp [test] at * <;> grind

theorem boundary (f r b : Nat) :
    test f r b b ↔ r≤b ∧ b<f := by
  simp [test] at * <;> grind

end Talmud.FatherMourningTimeline
