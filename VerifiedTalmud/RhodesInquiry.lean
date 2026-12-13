import VerifiedTalmud.Catalog

namespace Talmud.RhodesInquiry
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:2:12.
MODELING: Romanus reports a favorable ruling on the investigated family. Test whether observing the result decides between the exclusive and common-ground explanations proposed. Flags stand for available explanations. -/

def account (p : Person) (observed : Prop) (exclusive : Prop) (shared : Prop) := p=«rabbi-romanus» ∧ observed ∧ (exclusive ∨ shared)

theorem nonidentification  : account «rabbi-romanus» True False True ∧ account «rabbi-romanus» True True False := by
  unfold account at *
  grind

theorem discriminatingPremise (observed : Prop) (exclusive : Prop) (shared : Prop) : account «rabbi-romanus» observed exclusive shared → ¬shared → exclusive := by
  unfold account at *
  grind

end Talmud.RhodesInquiry
