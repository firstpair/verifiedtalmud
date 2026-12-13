import VerifiedTalmud.Catalog

namespace Talmud.GrandfatherSixth
open Catalog
set_option autoImplicit false

def divide (t a b r : Nat) := (2*a=t ∧ 3*b=t ∧ a+b+r+r=t)

theorem shares (t a b r : Nat) (x : divide t a b r) : 12*(a+r)=7*t ∧ 12*(b+r)=5*t := by
  unfold divide at *
  grind

theorem difference (t a b r : Nat) (x : divide t a b r) : 6*((a+r)-(b+r))=t ∧ a+r+(b+r)=t := by
  unfold divide at *
  grind

def contexts (p : Person) (m d a : Prop) := p=«ulla» ∧ ((m ↔ d) ∧ (d ↔ ¬a))

theorem comparison (m d a : Prop) (x : contexts «ulla» m d a) : (a ↔ ¬m) ∧ ¬(d ↔ a) := by
  unfold contexts at *
  grind

theorem isolation (m d a : Prop) (x : contexts «ulla» m d a) : ¬contexts «ulla» m (¬d) (¬a) ∧ contexts «ulla» (¬m) (¬d) (¬a) := by
  unfold contexts at *
  grind

end Talmud.GrandfatherSixth
