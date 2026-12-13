import VerifiedTalmud.Catalog

namespace Talmud.OvernightCustody
open Catalog
set_option autoImplicit false

def custody (h b l : Prop) := ((h ↔ b) ∧ (b ↔ l))

theorem custom (h b l : Prop) (x : custody h b l) : (l ↔ h) ∧ (¬h ↔ ¬l) := by
  unfold custody at *
  grind

theorem switch (h b l : Prop) (x : custody h b l) : custody (¬h) (¬b) (¬l) ∧ ¬custody (¬h) b l := by
  unfold custody at *
  grind

end Talmud.OvernightCustody
