import VerifiedTalmud.Catalog

namespace Talmud.MotherAnalogy
open Catalog
set_option autoImplicit false

def extensionTest (p : Person) (m s c t : Prop) := p=«rav-ashi» ∧ (m ∧ ¬s ∧ (m → c) ∧ (s → t))

theorem openTarget (m s c t : Prop) (x : extensionTest «rav-ashi» m s c t) : extensionTest «rav-ashi» m s c (¬t) ∧ c := by
  unfold extensionTest at *
  grind

theorem counter (m s c t : Prop) (x : extensionTest «rav-ashi» m s c t) (h : t ↔ s) : ¬(c → t) ∧ (c ↔ m) := by
  unfold extensionTest at *
  grind

end Talmud.MotherAnalogy
