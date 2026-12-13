import VerifiedTalmud.Catalog

namespace Talmud.TitheBasket
open Catalog
set_option autoImplicit false

def transfer (p : Person) (l t n : Prop) := p=«rabban-gamliel» ∧ ((t → n) ∧ l)

theorem insufficient (l n : Prop) : (transfer «rabban-gamliel» l False n ∧ ¬transfer «rabban-gamliel» l True n) ↔ l ∧ ¬n := by
  unfold transfer at *
  grind

theorem openResult (l n : Prop) : (transfer «rabban-gamliel» l True n ∧ transfer «rabban-gamliel» l False n) ↔ l ∧ n := by
  unfold transfer at *
  grind

end Talmud.TitheBasket
