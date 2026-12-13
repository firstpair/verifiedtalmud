import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 19b:4. Yose questions whether matching displacement equilibrates the parts by weight. Judah allows estimation.
MODEL: Illustrative weights 1,2,3 per volume unit. The numbers are a mathematical countermodel, not anatomy.
-/
namespace Talmud.DisplacementWeights
open Catalog

structure Mix where
  flesh : Nat
  sinew : Nat
  bone : Nat

def volume (x : Mix) := x.flesh + x.sinew + x.bone
def weight (x : Mix) := x.flesh + 2*x.sinew + 3*x.bone

def equilibrates (procedure : Person) (x y : Mix) :=
  procedure = «rabbi-yehudah-b-ilai» ∧ volume x = volume y

theorem exactCondition (x y : Mix) (h : equilibrates «rabbi-yehudah-b-ilai» x y) :
    weight x = weight y ↔ x.sinew + 2*x.bone = y.sinew + 2*y.bone := by
  unfold equilibrates volume at h
  unfold weight
  omega

def objection (v : Person) (x y : Mix) :=
  v = «rabbi-yose-b-chalafta» ∧ weight x ≠ weight y

theorem unbounded (n : Nat) : ∃ x y, equilibrates «rabbi-yehudah-b-ilai» x y ∧
    objection «rabbi-yose-b-chalafta» x y ∧ weight x + n < weight y := by
  refine ⟨⟨n+2,1,1⟩, ⟨1,1,n+2⟩, ?_⟩
  simp [equilibrates, objection, volume, weight]
  omega

end Talmud.DisplacementWeights
