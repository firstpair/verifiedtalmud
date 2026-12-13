import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 23a:7-9. Rav Mattana reports Samuel’s explanation of immersion through residue surviving completion.
MODEL: Use a contact before completion and an exclusive drying time. Ignore later contacts because the maker guards the completed vessel.
-/
namespace Talmud.VesselCompletionMoisture
open Catalog

def test (v w : Person) (a c d : Nat) := v=«rav-matenah» ∧ w=«shmuel-(amora)» ∧ (a<c ∧ c<d)

theorem criterion (a c d : Nat) (q : test «rav-matenah» «shmuel-(amora)» a c d) :
    2≤d-a ∧ d-a=(c-a)+(d-c) := by
  simp [test,«rav-matenah»,«shmuel-(amora)»] at * <;> grind

theorem boundary (a c d : Nat) (q : test «rav-matenah» «shmuel-(amora)» a c d) :
    ¬test «rav-matenah» «shmuel-(amora)» a (c+1) d ↔ c+1=d := by
  simp [test,«rav-matenah»,«shmuel-(amora)»] at * <;> grind

end Talmud.VesselCompletionMoisture
