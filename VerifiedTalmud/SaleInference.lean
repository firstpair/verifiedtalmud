import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 155b:5. An observer infers Rava's view of the threshold year from an invalid sale. The Gemara supplies a second reason.
MODEL: With other requirements satisfied, competence and passing the age test are both required.
-/
namespace Talmud.SaleInference
open Catalog

def valid (v : Person) (oldEnough competent : Prop) :=
  v=«rava» ∧ oldEnough ∧ competent

theorem identifies (c : Prop) :
    (∀ age, ¬valid «rava» age c → ¬age) ↔ c := by
  constructor
  · intro h; apply Classical.byContradiction
    intro n; exact h True (fun hv => n hv.2.2) trivial
  · exact fun h _ f a => f ⟨rfl,a,h⟩

theorem confounded (a b : Prop) :
    (valid «rava» a False ↔ valid «rava» b False) ∧
    ((valid «rava» a True ↔ valid «rava» b True) ↔ (a ↔ b)) := by
  simp [valid]

end Talmud.SaleInference
