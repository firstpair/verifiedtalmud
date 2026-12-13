import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 48a:14. Shmuel confines Rav Mattana’s cited disqualification to the kidney in reply to an objection about the lung.
MODEL: Compare a generalized application of the fluid distinction with its correction for the two organs and fluids mentioned only.
-/
namespace Talmud.OrganSpecificReply
open Catalog

def test (v : Person) (kidney opaqueFluid : Prop) := v=«shmuel-(amora)» ∧ kidney ∧ opaqueFluid ∨ v=«rav-matenah» ∧ opaqueFluid

theorem criterion (k o : Prop) :
    test «rav-matenah» k o ∧ ¬test «shmuel-(amora)» k o ↔ ¬k ∧ o := by
  simp [test,«shmuel-(amora)»,«rav-matenah»] at * <;> grind

theorem boundary (k : Prop) :
    (∀ o : Prop, test «shmuel-(amora)» k o ↔ test «rav-matenah» k o) ↔ k := by
  constructor
  · intro h
    simpa [test,«shmuel-(amora)»,«rav-matenah»] using h True
  · intro h o
    simp [test,«shmuel-(amora)»,«rav-matenah»,h]

end Talmud.OrganSpecificReply
