import VerifiedTalmud.Catalog

namespace Talmud.ChamberCoins
open Catalog
set_option autoImplicit false

/- The original sacred status of the money persists only for a chamber
   coin not yet redeemed. Exclude other origins of consecration. -/
def presumption (p : Person) (chamber outside redeemed : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ (chamber → outside → redeemed)

def sacred (chamber redeemed : Prop) := chamber ∧ ¬redeemed

theorem exclusion (c x r : Prop) :
    presumption «rabbi-yochanan-b-napacha» c x r ↔ ¬(x ∧ sacred c r) := by
  unfold presumption sacred
  grind

theorem origin_limit :
    ¬∃ classify : Prop → Prop → Prop, ∀ c r,
      presumption «rabbi-yochanan-b-napacha» c True r →
      (classify True (sacred c r) ↔ c) := by
  rintro ⟨f,h⟩
  have a := h True True ⟨rfl,fun _ _ => trivial⟩
  have b := h False False ⟨rfl,fun h _ => h⟩
  simp [sacred] at a b
  contradiction

theorem no_converse :
    ¬∀ x r, presumption «rabbi-yochanan-b-napacha» True x r → r → x := by
  intro h
  exact h False True ⟨rfl,fun _ _ => trivial⟩ trivial

end Talmud.ChamberCoins
