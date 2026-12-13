import VerifiedTalmud.Catalog

namespace Talmud.EdomiteBarley
open Catalog

/- SOURCE: Ketubot 64b:17.
MODELING: Model the local doubled allotment on the explanation of Yose's remark, not a universal ban outside Edom. -/

def ratio (p : Person) (wheat : Nat) (barley : Nat) := p=«rabbi-yose-b-chalafta» ∧ 0<wheat ∧ barley=2*wheat

theorem balance (wheat : Nat) (barley : Nat) : ratio «rabbi-yose-b-chalafta» wheat barley → barley-wheat=wheat ∧ 3*(barley-wheat)=barley+wheat := by
  unfold ratio at *
  grind

theorem changingScale (wheat : Nat) (barley : Nat) : ratio «rabbi-yose-b-chalafta» wheat barley → ∀ a b : Nat, ratio «rabbi-yose-b-chalafta» a b → (wheat<a ↔ barley<b) ∧ b-barley=2*(a-wheat) := by
  unfold ratio at *
  grind

end Talmud.EdomiteBarley
