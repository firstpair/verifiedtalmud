import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Berakhot 2:8:7. MODELING Represent Levi’s a fortiori comparison with a common threshold and a weak order on the two occasions. The scale is illustrative. -/
namespace Talmud.EulogyInference
open Catalog

def comparison (p family : Person) (found lost : Nat) :=
  p = «rabbi-levi» ∧ family = «joseph» ∧ found ≤ lost
def overcome (threshold event : Nat) := threshold ≤ event
theorem forward (n x y : Nat) (h : comparison «rabbi-levi» «joseph» x y) (k : overcome n x) :
    overcome n y := Nat.le_trans k h.2.2
theorem exact (x y : Nat) :
    comparison «rabbi-levi» «joseph» x y ↔ ∀ n, overcome n x → overcome n y := by
  constructor
  · intro h n
    exact forward n x y h
  · exact fun h => ⟨rfl,rfl,h x (Nat.le_refl _)⟩
theorem irreversible (x y : Nat) (h : x < y) :
    comparison «rabbi-levi» «joseph» x y ∧ ∃ n, overcome n y ∧ ¬overcome n x :=
  ⟨⟨rfl,rfl,Nat.le_of_lt h⟩,y,Nat.le_refl _,Nat.not_le_of_gt h⟩

end Talmud.EulogyInference
