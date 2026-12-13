import VerifiedTalmud.Catalog

namespace Talmud.RecordDefenses
open Catalog
set_option autoImplicit false

def credit (p : Person) (d w : Prop) := p=«mar-b-rav-ashi» ∧ d ∧ w

theorem difference (d w : Prop) : (credit «mar-b-rav-ashi» d w ∧ ¬credit «rav-nachman-b-yaakov» d w) ↔ d ∧ w := by
  have h : «rav-nachman-b-yaakov» ≠ «mar-b-rav-ashi» := by decide
  simp [credit,h]

theorem identify (p : Person) (d w : Prop) (h : credit p d w) : p≠«rav-nachman-b-yaakov» ∧ ¬credit p (¬d) w := by
  have y : «rav-nachman-b-yaakov» ≠ «mar-b-rav-ashi» := by decide
  unfold credit at *
  grind

end Talmud.RecordDefenses
