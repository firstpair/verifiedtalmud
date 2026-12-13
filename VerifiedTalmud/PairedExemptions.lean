import VerifiedTalmud.Catalog

namespace Talmud.PairedExemptions
open Catalog
set_option autoImplicit false

def cases (p : Person) (e h b : Prop) := p=«rebbi-abba-b-rebbi-mamal» ∧ (e ∧ ¬h ∧ b ∨ ¬e ∧ h ∧ ¬b)

theorem contrast (e h b : Prop) (x : cases «rebbi-abba-b-rebbi-mamal» e h b) : (h ↔ ¬b) ∧ (e ↔ b) := by
  unfold cases at *
  grind

theorem reverse (e h b : Prop) (x : cases «rebbi-abba-b-rebbi-mamal» e h b) : cases «rebbi-abba-b-rebbi-mamal» (¬e) b h ∧ ¬cases «rebbi-abba-b-rebbi-mamal» (¬e) h b := by
  unfold cases at *
  grind

end Talmud.PairedExemptions
