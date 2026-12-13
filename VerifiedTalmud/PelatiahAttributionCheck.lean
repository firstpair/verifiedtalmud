import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 72b:4-9. The Gemara rejects fixing Shmuel’s reading of Pelatiah from his statement about Meshan.
MODEL: In the suggested favorable narrative the transferred group raises the stated lineage concern only if the earlier authority persists. The alternative reading introduces no such group here. This tests the argument alone.
-/
namespace Talmud.PelatiahAttributionCheck
open Catalog

def test (v : Person) (f a : Prop) := v=«shmuel-(amora)» ∧ (¬(f ∧ a))

theorem criterion (a : Prop) :
    test «shmuel-(amora)» True a ∧ test «shmuel-(amora)» False a ↔ ¬a := by
  simp [test] at * <;> grind

theorem boundary (f : Prop) :
    test «shmuel-(amora)» f False ∧ ¬test «shmuel-(amora)» f True ↔ f := by
  simp [test] at * <;> grind

end Talmud.PelatiahAttributionCheck
