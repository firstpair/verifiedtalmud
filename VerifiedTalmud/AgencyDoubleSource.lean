import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 41b:7-9. The agency discussion tests which domain can be inferred from the other two.
MODEL: Restrict attention to the objections from relative ordinariness and efficacy by thought. Track candidate target as offerings, divorce or teruma with no overlap.
-/
namespace Talmud.AgencyDoubleSource
open Catalog

def test (o d c t : Prop) := ¬(o ∧ c) ∧ ¬(d ∧ t)

theorem criterion (o d : Prop) :
    test o d True True ↔ ¬o ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (o d c t : Prop) (q : ¬(o ∧ d)) :
    ¬test o d c t ∧ test o d False t ↔ o ∧ c := by
  simp [test] at * <;> grind

end Talmud.AgencyDoubleSource
