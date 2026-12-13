import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 4:6:9. Rabbi Jeremiah’s report in Rabbi Yohanan’s name retains the tithe obligation even after abandonment on the view denying an exemption by land acquisition.
MODEL: Model the force of this reported implication alone. Flag e marks acquisition as exempting, a abandonment, t obligation. Assume the stated even includes the ordinary case. Do not identify the competing report with this one.
-/
namespace Talmud.TitheAttributionBranches
open Catalog

def test (v w : Person) (e a t : Prop) := v=«rabbi-yirmeyah» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((¬e → t) ∧ (a ∧ ¬e → t))

theorem criterion (e a : Prop) :
    test «rabbi-yirmeyah» «rabbi-yochanan-b-napacha» e a False ∧ test «rabbi-yirmeyah» «rabbi-yochanan-b-napacha» e (¬a) False ↔ e := by
  simp [test,«rabbi-yirmeyah»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (e t : Prop) (q : test «rabbi-yirmeyah» «rabbi-yochanan-b-napacha» e True t) (h : ¬t) :
    e ∧ test «rabbi-yirmeyah» «rabbi-yochanan-b-napacha» e False True := by
  simp [test,«rabbi-yirmeyah»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.TitheAttributionBranches
