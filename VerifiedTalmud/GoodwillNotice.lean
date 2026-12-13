import VerifiedTalmud.Catalog

namespace Talmud.GoodwillNotice
open Catalog
set_option autoImplicit false

def gift (o g n : Prop) := (¬o ∧ g ∧ n)

theorem notice (o g : Prop) : (gift o g True ∧ ¬gift o g False) ↔ ¬o ∧ g := by
  unfold gift at *
  grind

theorem pledge (o g n : Prop) (h : gift o g n) : ¬gift True g n ∧ ¬gift o False n ∧ gift False g True := by
  unfold gift at *
  grind

end Talmud.GoodwillNotice
