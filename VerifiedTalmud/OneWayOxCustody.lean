import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 45b:5-7. Rava explains Rabbi Elazar’s asymmetry by the understood scope of guarding an ox known to gore.
MODEL: Test the reported pair of rulings, liability for damage caused and exemption for damage suffered. Separate outward and inward commitments under the same undertaking. Each specific liability is tested when its corresponding damage has occurred.
-/
namespace Talmud.OneWayOxCustody
open Catalog

def test (v w : Person) (a b r s : Prop) := v=«rabbi-elazar-b-pedat» ∧ w=«rava» ∧ ((r ↔ a) ∧ (s ↔ b))

theorem criterion (a b : Prop) :
    test «rabbi-elazar-b-pedat» «rava» a b True False ↔ (a ∨ b) ∧ ¬b := by
  simp [test,«rabbi-elazar-b-pedat»,«rava»] at * <;> grind

theorem boundary (r s : Prop) :
    (∃ a : Prop, test «rabbi-elazar-b-pedat» «rava» a a r s) ↔ (r ↔ s) := by
  constructor
  · rintro ⟨a,_,_,h,q⟩
    exact h.trans q.symm
  · exact fun h => ⟨s,rfl,rfl,h,Iff.rfl⟩

end Talmud.OneWayOxCustody
