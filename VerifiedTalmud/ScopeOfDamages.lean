import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 77a:1-2. Rav Mesharshiyya explains the exemption by restricting the earlier text to its own domain.
MODEL: Test whether the inference alone reaches civil compensation despite an express limitation. Other bases of payment are excluded.
-/
namespace Talmud.ScopeOfDamages
open Catalog

def test (v : Person) (broader restricted analogous : Prop) := v=«rav-mesharshiya» ∧ broader ∧ analogous ∧ ¬restricted

theorem criterion (b r a : Prop) :
    (test «rav-mesharshiya» b False a ∧ ¬test «rav-mesharshiya» b r a) ↔ b ∧ r ∧ a := by
  simp [test] at * <;> grind

theorem boundary (b r a : Prop) (h : r) :
    ¬test «rav-mesharshiya» (¬b) r a ∧ ¬test «rav-mesharshiya» b r (¬a) := by
  simp [test] at * <;> grind

end Talmud.ScopeOfDamages
