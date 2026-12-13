import VerifiedTalmud.Catalog

namespace Talmud.FastRefrain
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:10:1–2.
MODELING: The account in Hananiah ben Teradyon’s time reports Amen. The Temple response differs. Test whether the reported response itself could be copied to the Temple, leaving the scope of the eastern-gate restriction open. -/

def reported (p : Person) (amen : Prop) := p=«rabbi-hananyah-b-teradyon» ∧ amen
def temple (n amens praises : Nat) := amens=0 ∧ praises=n

theorem inconsistent (n a b : Nat) (h : reported «rabbi-hananyah-b-teradyon» (0<a)) : ¬temple n a b := by
  unfold reported temple at *
  grind

theorem replaceAll (n a : Nat) (h : reported «rabbi-hananyah-b-teradyon» (0<a)) : temple n 0 a ↔ a=n ∧ 0<n := by
  unfold reported temple at *
  grind

end Talmud.FastRefrain
