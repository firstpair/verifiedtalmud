import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 28b:9-10. Rav Ḥisda and Rav Sheshet each give the other’s presence as an example of attracting a public audience.
MODEL: Treat the examples as sufficient grounds only. Allow an independently established public gathering.
-/
namespace Talmud.ReciprocalEulogies
open Catalog

def test (v : Person) (hisda sheshet other : Prop) := other ∨ (v=«rav-chisda» ∧ sheshet) ∨ (v=«rav-sheshet» ∧ hisda)

theorem distinct (h s o : Prop) :
    test «rav-chisda» h s o ∧ ¬test «rav-sheshet» h s o ↔ s ∧ ¬h ∧ ¬o := by
  simp [test,«rav-chisda»,«rav-sheshet»] at * <;> grind

theorem combine (h s o : Prop) :
    test «rav-chisda» h s o ∧ test «rav-sheshet» h s o ↔ o ∨ (s ∧ h) := by
  simp [test,«rav-chisda»,«rav-sheshet»] at * <;> grind

end Talmud.ReciprocalEulogies
