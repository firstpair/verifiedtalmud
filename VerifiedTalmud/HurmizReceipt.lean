import VerifiedTalmud.Catalog

namespace Talmud.HurmizReceipt
open Catalog

/- SOURCE: Bava Batra 10b:13–14.
MODELING: Assume the same four hundred dinars were redirected and fully distributed. Analyze the difference between refusal of the gift and an objection to a presumed destination. -/

def gift (p : Person) (first second : Nat) := p=«ifera-hurmiz» ∧ first+second=400
def accepts (p : Person) (n : Nat) := (p=«rabbi-ammi» ∧ n=0) ∨ (p=rava ∧ n=400)

theorem secondReceipt (x y : Nat) (h : gift «ifera-hurmiz» x y) (k : accepts «rabbi-ammi» x) : accepts rava y := by
  have ne : «rabbi-ammi» ≠ rava := by decide
  unfold accepts gift at *; grind

theorem noResidual (x y : Nat) (h : accepts rava (x+y)) (k : x=400) : y=0 := by
  unfold accepts at *; grind

end Talmud.HurmizReceipt
