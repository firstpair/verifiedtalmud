import VerifiedTalmud.Catalog

namespace Talmud.SubsistenceGift
open Catalog
set_option autoImplicit false

def reserve (p : Person) (l : Prop) (n r : Nat) := n≤r ∧ (p=«rav» ∧ l ∨ p=«rav-yirmeyah-b-abba»)

theorem difference (l : Prop) (n r : Nat) : reserve «rav-yirmeyah-b-abba» l n r ∧ ¬reserve «rav» l n r ↔ ¬l ∧ n≤r := by
  have distinct : «rav» ≠ «rav-yirmeyah-b-abba» := by decide
  unfold reserve at *
  grind

theorem stretch (n r k : Nat) (h : reserve «rav» True n r) : reserve «rav-yirmeyah-b-abba» False (n+k) r ↔ k≤r-n := by
  have distinct : «rav» ≠ «rav-yirmeyah-b-abba» := by decide
  unfold reserve at *
  grind

end Talmud.SubsistenceGift
