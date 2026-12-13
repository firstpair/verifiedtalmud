import VerifiedTalmud.Catalog

namespace Talmud.CerealThird
open Catalog
set_option autoImplicit false

def thirds (p : Person) (b : Prop) (c t : Nat) := (p=«rav-yosef-b-chiyya» ∧ b ∨ p=«rav-pappa» ∧ ¬b) ∧ t=3*c

theorem equal (c t u : Nat) (h : thirds «rav-yosef-b-chiyya» True c t) (k : thirds «rav-pappa» False c u) : t=u ∧ ¬thirds «rav-pappa» True c t := by
  have distinct : «rav-yosef-b-chiyya» ≠ «rav-pappa» := by decide
  unfold thirds at *
  grind

theorem unique (p : Person) (b : Prop) (c d t : Nat) (h : thirds p b c t) (k : thirds p b d t) : c=d ∧ t-c=2*d ∧ (p=«rav-yosef-b-chiyya» ↔ b) := by
  have distinct : «rav-yosef-b-chiyya» ≠ «rav-pappa» := by decide
  unfold thirds at *
  grind

end Talmud.CerealThird
