import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 35b:3-4. Abaye starts from signatures, Rabba from receipt, Rava from completion of the proclamation.
MODEL: Assume ordered events and ultimate acquisition by the creditor. Integer time is measured from a common origin.
-/
namespace Talmud.ProduceAccrual
open Catalog

def entitled (v : Person) (s r e t : Nat) :=
  (if v=«abaye» then s else if v=«rabbah-b-nachmani» then r else e) ≤ t

theorem order (s r e t : Nat) (h : s≤r) (k : r≤e) :
    (entitled «rava» s r e t → entitled «rabbah-b-nachmani» s r e t) ∧ (entitled «rabbah-b-nachmani» s r e t → entitled «abaye» s r e t) := by
  simp [entitled,«rava»,«abaye»,«rabbah-b-nachmani»]; omega

theorem agreement (s r e t : Nat) (h : s≤e) :
    (entitled «abaye» s r e t ↔ entitled «rava» s r e t) ↔ t<s ∨ e≤t := by
  simp [entitled,«rava»,«abaye»,«rabbah-b-nachmani»]; omega

end Talmud.ProduceAccrual
