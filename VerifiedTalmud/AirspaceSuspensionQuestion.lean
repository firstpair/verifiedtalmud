import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 88a:1-4. Rav Ashi distinguishes the priest above the altar from a person standing below with an object suspended above.
MODEL: Treat the unresolved instance as a free answer. The first flag denotes a holder on the altar. Isolate only the airspace test.
-/
namespace Talmud.AirspaceSuspensionQuestion
open Catalog

def test (v : Person) (h t : Prop) := v=«rav-ashi» ∧ (h ∨ t)

theorem criterion (h t : Prop) :
    test «rav-ashi» h t ∧ test «rav-ashi» h (¬t) ↔ h := by
  simp [test] at * <;> grind

theorem boundary (h t : Prop) (q : ¬test «rav-ashi» h t) :
    ¬h ∧ test «rav-ashi» h (¬t) ∧ test «rav-ashi» (¬h) t := by
  simp [test] at * <;> grind

end Talmud.AirspaceSuspensionQuestion
