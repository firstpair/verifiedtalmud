import VerifiedTalmud.Catalog

namespace Talmud.DesertAccount
open Catalog
set_option autoImplicit false

def interpretation (p : Person) (b l s : Prop) := p=«rava-bar-ulla» ∧ (b ∧ l ∧ (s → (b ↔ ¬l)))

theorem reject (b l s : Prop) (a : interpretation «rava-bar-ulla» b l s) : ¬s ∧ ¬(b ↔ ¬l) := by
  unfold interpretation at *
  grind

theorem cost (b l : Prop) (x : b ↔ ¬l) : (interpretation «rava-bar-ulla» b True False ↔ ¬l) ∧ (interpretation «rava-bar-ulla» True l False ↔ ¬b) := by
  unfold interpretation at *
  grind

end Talmud.DesertAccount
