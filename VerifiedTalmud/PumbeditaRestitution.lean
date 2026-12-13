import VerifiedTalmud.Catalog
/-! 12a:2–4. CASE Rav Nahman orders restoration after the collection by Rav Hana bar Bizna. Model full restoration and full compensation as alternatives for the stated amount. -/
namespace Talmud.PumbeditaRestitution
open Catalog

def remedy (judge reviewer : Person) (value restored charged : Nat) :=
  judge = «rabbi-chana-b-bizna» ∧ reviewer = «rav-nachman-b-yaakov» ∧
  ((restored = value ∧ charged = 0) ∨ (restored = 0 ∧ charged = value))

theorem conserved (v x y : Nat) (h : remedy «rabbi-chana-b-bizna» «rav-nachman-b-yaakov» v x y) : x + y = v := by
  rcases h.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem alternative (v x y : Nat) (hv : v > 0) (h : remedy «rabbi-chana-b-bizna» «rav-nachman-b-yaakov» v x y) :
    y > 0 ↔ x = 0 := by
  rcases h.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

end Talmud.PumbeditaRestitution
