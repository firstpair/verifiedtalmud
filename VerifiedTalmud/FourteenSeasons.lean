import VerifiedTalmud.Catalog

namespace Talmud.FourteenSeasons
open Catalog
set_option autoImplicit false

def mature (p : Person) (y : Nat) := p=«rabbi-elazar-b-shimon» ∧ (7+7<y)

theorem division (y : Nat) (x : y>7) : (mature «rabbi-elazar-b-shimon» y ↔ 7<y-7) ∧ (¬mature «rabbi-elazar-b-shimon» y ↔ y-7≤7) := by
  unfold mature at *
  grind

theorem cross (y k : Nat) (h : ¬mature «rabbi-elazar-b-shimon» y) : mature «rabbi-elazar-b-shimon» (y+k) ↔ 14-y<k := by
  unfold mature at *
  grind

end Talmud.FourteenSeasons
