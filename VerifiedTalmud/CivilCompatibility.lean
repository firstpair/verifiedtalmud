import VerifiedTalmud.Catalog

namespace Talmud.CivilCompatibility
open Catalog
set_option autoImplicit false

def decides (p : Person) (r g v : Prop) := (p=«rav-nachman-b-yaakov» ∧ (r ↔ v)) ∨ (p=«rabban-gamliel» ∧ (g ↔ v))

theorem consistency (r g v : Prop) (x : decides «rav-nachman-b-yaakov» r g v) (y : decides «rabban-gamliel» r g v) : r ↔ g := by
  have distinct : «rav-nachman-b-yaakov» ≠ «rabban-gamliel» := by decide
  unfold decides at *
  grind

theorem inconsistent (r g : Prop) (x : ¬(r ↔ g)) : ¬∃ v : Prop, decides «rav-nachman-b-yaakov» r g v ∧ decides «rabban-gamliel» r g v := by
  rintro ⟨v,a,b⟩
  exact x (consistency r g v a b)

end Talmud.CivilCompatibility
