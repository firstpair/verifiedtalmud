import VerifiedTalmud.Catalog

namespace Talmud.SaleInjury
open Catalog
set_option autoImplicit false

def sale (p : Person) (h m f : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬h ∧ m ∧ f)

theorem qualification (h m : Prop) : (sale «rabbi-yehudah-b-ilai» h m True ∧ ¬sale «rabbi-yehudah-b-ilai» h m False) ↔ ¬h ∧ m := by
  unfold sale at *
  grind

theorem safeguard (h f : Prop) : (¬sale «rabbi-yehudah-b-ilai» h True f ∧ ¬h) ↔ ¬h ∧ ¬f := by
  unfold sale at *
  grind

end Talmud.SaleInjury
