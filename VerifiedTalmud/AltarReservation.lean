import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 33b:4-5. Rabbi Zeira explains why exemption from standing and valuation need not permit ordinary redemption where altar fitness persists.
MODEL: Compare an exemption alone with exemption constrained by exclusive altar destination.
-/
namespace Talmud.AltarReservation
open Catalog

def test (v : Person) (exempt fit : Prop) := v=«rav-zera» ∧ exempt ∧ ¬fit

theorem exception (e f : Prop) :
    (e ∧ ¬test «rav-zera» e f) ↔ e ∧ f := by
  simp [test] at * <;> grind

theorem inference (e f : Prop) (h : test «rav-zera» e f) :
    ¬test «rav-zera» e (¬f) ∧ ¬test «rav-zera» (¬e) f := by
  simp [test] at * <;> grind

end Talmud.AltarReservation
