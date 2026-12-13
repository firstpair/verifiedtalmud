import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 18b:5-6. The two recensions differ on where Rav Ashi and Rav Yirmeya of Difti disagree.
MODEL: Represent permission in the oven only. Exclude direct roasting on coals.
-/
namespace Talmud.OvenRecensions
open Catalog

def test (v : Person) (later kid sealedOven : Prop) := v=«rav-ashi» ∧ (later ∨ kid ∨ sealedOven)

theorem diagnostic (k s : Prop) :
    (test «rav-ashi» True k s ∧ ¬test «rav-ashi» False k s) ↔ ¬k ∧ ¬s := by
  simp [test] at * <;> grind

theorem inversion (k s : Prop) :
    (test «rav-ashi» False k s ∧ test «rav-ashi» False (¬k) (¬s)) ↔ ¬(k ↔ s) := by
  simp [test] at * <;> grind

end Talmud.OvenRecensions
