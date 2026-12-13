import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 3:5:2. Zeira and colleagues transmit Hoshaia’s restriction of accompanying gold and silver to designated adornments.
MODEL: Compare unrestricted association with the ornament reading, including attached and accompanying items.
-/
namespace Talmud.MountainAdornmentScope
open Catalog

def test (v : Person) (strict attached alongside ornament : Prop) := v=«rav-zera» ∧ (attached ∨ alongside) ∧ (strict → ornament)

theorem criterion (a b o : Prop) :
    test «rav-zera» False a b o ∧ ¬test «rav-zera» True a b o ↔ ¬o ∧ (a ∨ b) := by
  simp [test] at * <;> grind

theorem boundary (a o : Prop) :
    test «rav-zera» True a True o ∧ ¬test «rav-zera» True a False o ↔ ¬a ∧ o := by
  simp [test] at * <;> grind

end Talmud.MountainAdornmentScope
