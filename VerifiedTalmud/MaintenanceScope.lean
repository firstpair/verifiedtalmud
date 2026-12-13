import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 64a:2-3. Rabbi Akiva extends the mixed-seed prohibition to maintaining the mixture.
MODEL: Compare the stated acts alone. Active cultivation includes sowing, weeding and covering.
-/
namespace Talmud.MaintenanceScope
open Catalog

def test (v : Person) (active maintaining : Prop) := v=«rabbi-akiva» ∧ (active ∨ maintaining)

theorem extension (a m : Prop) :
    (test «rabbi-akiva» a m ∧ ¬a) ↔ ¬a ∧ m := by
  simp [test] at * <;> grind

theorem joint (a b c d : Prop) :
    test «rabbi-akiva» (a ∨ b) (c ∨ d) ↔ test «rabbi-akiva» a c ∨ test «rabbi-akiva» b d := by
  simp [test] at * <;> grind

end Talmud.MaintenanceScope
