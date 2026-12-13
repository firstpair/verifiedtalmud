import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 6:1:4. Rav Huna’s report combines exemption from the cooking restriction with suitability for eruv tavshilin for food edible raw.
MODEL: Retain only the sufficient condition and leave the smoking and vow questions open.
-/
namespace Talmud.RawEdibleInference
open Catalog

def test (v : Person) (r c e : Prop) := v=«rav-huna» ∧ (r → ¬c ∧ e)

theorem criterion (r c e : Prop) (h : test «rav-huna» r c e) (q : c ∨ ¬e) :
    ¬r := by
  simp [test] at * <;> grind

theorem boundary (c e : Prop) :
    test «rav-huna» True c e ∧ test «rav-huna» False c e ↔ ¬c ∧ e := by
  simp [test] at * <;> grind

end Talmud.RawEdibleInference
