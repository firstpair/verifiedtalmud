import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 38a:5. Rav Ashi and Rabbah dispute whether a statutory fine survives a competing capital liability.
MODEL: Fix established monetary liability before any exclusion. Compare concurrent penalties with ordinary cases. The predicate tracks surviving payment only.
-/
namespace Talmud.FineNoveltyException
open Catalog

def test (v : Person) (f c : Prop) := (v=«rav-ashi» ∧ ¬c ∨ v=«rabbah-b-nachmani» ∧ (¬c ∨ f))

theorem criterion (f c : Prop) :
    test «rabbah-b-nachmani» f c ∧ ¬test «rav-ashi» f c ↔ f ∧ c := by
  simp [test,«rav-ashi»,«rabbah-b-nachmani»] at * <;> grind

theorem boundary (f c : Prop) :
    (test «rabbah-b-nachmani» f c ↔ test «rabbah-b-nachmani» f (¬c)) ↔ f := by
  simp [test,«rav-ashi»,«rabbah-b-nachmani»] at * <;> grind

end Talmud.FineNoveltyException
