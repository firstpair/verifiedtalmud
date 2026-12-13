import VerifiedTalmud.Catalog

namespace Talmud.DefamationHire
open Catalog
set_option autoImplicit false

def monetary (p : Person) (h m : Prop) := p=«rabbi-abahu» ∧ (h → m)

theorem reject (h m : Prop) (x : monetary «rabbi-abahu» h m) (a : ¬m) : ¬h ∧ monetary «rabbi-abahu» False m := by
  unfold monetary at *
  grind

theorem insufficient (m : Prop) : (monetary «rabbi-abahu» True m ∧ monetary «rabbi-abahu» False m) ↔ m := by
  unfold monetary at *
  grind

end Talmud.DefamationHire
