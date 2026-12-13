import VerifiedTalmud.Catalog

namespace Talmud.InheritanceExtension
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 8:1:2.
MODELING: Test the daughter’s statutory transfer as an extension on absence of sons against equal standing. Only immediate children and no intervening line. -/

def transfer (p : Person) (sons : Nat) (daughters : Nat) := p=«rabbi-yishmael-b-elisha» ∧ sons=0 ∧ 0<daughters

def equality (daughters : Nat) := 0<daughters

theorem mixedFamily (sons : Nat) (daughters : Nat) : equality daughters ∧ ¬transfer «rabbi-yishmael-b-elisha» sons daughters ↔ 0<sons ∧ 0<daughters := by
  unfold transfer equality at *
  grind

theorem firstSon (sons : Nat) (daughters : Nat) : transfer «rabbi-yishmael-b-elisha» sons daughters → ¬transfer «rabbi-yishmael-b-elisha» (sons+1) daughters ∧ equality daughters := by
  unfold transfer equality at *
  grind

end Talmud.InheritanceExtension
