import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 76b:1. Rava praises Rav Akavya’s matching of the mode of expulsion to the mode of absorption at a vessel rim.
MODEL: Compare splash-level contact and fuller contact as an ordered two-level abstraction. Require treatment reaching the relevant mode and make no practical ruling for other materials.
-/
namespace Talmud.VesselRimAnalogy
open Catalog

def test (v : Person) (a f : Prop) := v=«rava» ∧ ((a → f))

theorem criterion (a f : Prop) :
    test «rava» a f ∧ ¬test «rava» True f ↔ ¬a ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (a f : Prop) (q : ¬test «rava» a f) :
    test «rava» False f ∧ test «rava» a True ∧ ¬test «rava» a False := by
  simp [test] at * <;> grind

end Talmud.VesselRimAnalogy
