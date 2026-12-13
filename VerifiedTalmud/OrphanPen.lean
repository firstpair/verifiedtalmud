import VerifiedTalmud.Catalog

namespace Talmud.OrphanPen
open Catalog
set_option autoImplicit false

def enters (p : Person) (hide otherBar : Prop) :=
  ¬otherBar ∧ (p = «rabbi-yehoshua-b-hananyah» ∧ hide)

theorem independentBar (hide bar : Prop) (blocked : bar) :
    ¬enters «rabbi-yehoshua-b-hananyah» hide bar := by
  simp [enters, blocked]

theorem hideDecisive (bar : Prop) :
    (enters «rabbi-yehoshua-b-hananyah» True bar ∧ ¬enters «rabbi-yehoshua-b-hananyah» False bar) ↔ ¬bar := by
  simp [enters]

end Talmud.OrphanPen
