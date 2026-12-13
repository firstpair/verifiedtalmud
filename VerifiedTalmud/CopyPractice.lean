import VerifiedTalmud.Catalog

namespace Talmud.CopyPractice
open Catalog
set_option autoImplicit false

def evidence (p : Person) (g n : Prop) := p=«rav-pappa» ∧ g ∧ ¬n

theorem objection (g n : Prop) (a : ¬n) : ¬evidence «rav-pappa» g n ↔ ¬g := by
  unfold evidence at *
  grind

theorem need (g n : Prop) (h : evidence «rav-pappa» g n) : g ∧ ¬evidence «rav-pappa» False n ∧ ¬evidence «rav-pappa» g True := by
  unfold evidence at *
  grind

end Talmud.CopyPractice
