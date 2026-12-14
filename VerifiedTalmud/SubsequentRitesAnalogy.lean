import VerifiedTalmud.Catalog

namespace Talmud.SubsequentRitesAnalogy
open Catalog
set_option autoImplicit false

def extendsAll (p : Person) (a b c x : Prop) := p=«rabbi-yaakov-b-zavdi» ∧ (x → a ∧ b ∧ c)

theorem denial (a b c x : Prop) (h : extendsAll «rabbi-yaakov-b-zavdi» a b c x) (k : ¬a ∨ ¬b ∨ ¬c) : ¬x := by
  unfold extendsAll at *
  grind

theorem single : ¬(∀ a b c x : Prop, (x → a) → extendsAll «rabbi-yaakov-b-zavdi» a b c x) := by
 intro h
 have t := h True False False True (by simp)
 simp [extendsAll] at t

end Talmud.SubsequentRitesAnalogy
