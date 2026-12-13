import VerifiedTalmud.Damages
import VerifiedTalmud.Catalog

namespace Talmud.StoneVessels
open Catalog BavaKamma

/- SOURCE: Bava Kamma 28b:10–12.
MODELING: Reuse the existing Pit rule for vessel damage. Rav uses it for the abandoned object only. Shmuel applies it independently of abandonment. Compare the readings under the same selected vessel rule, not as rulings for all damage cases. -/

def liable (p : Person) (o : Opinions) (abandoned : Prop) :=
  (p = rav ∧ ¬abandoned) ∨ pitLiability o 0 .vessels .injury = .full

theorem test (o : Opinions) (a : Prop) :
    liable «shmuel-(amora)» o a ↔ o.vesselsInPit = .yehuda := by
  have h : «shmuel-(amora)» ≠ rav := by decide
  simp [liable,h,pitLiability]
  <;> split <;> simp_all

theorem splitCases (o : Opinions) (a : Prop) :
    (liable rav o a ∧ ¬liable «shmuel-(amora)» o a)
    ↔ ¬a ∧ o.vesselsInPit = .sages := by
  rw [test]
  cases h : o.vesselsInPit <;> simp [liable,pitLiability,h]

theorem agreement (o : Opinions) :
    (∀ a, liable rav o a ↔ liable «shmuel-(amora)» o a)
      ↔ o.vesselsInPit = .yehuda := by
  constructor
  · intro h
    exact (test o False).mp ((h False).mp (.inl ⟨rfl,id⟩))
  · intro h a
    simp [liable,pitLiability,h]

end Talmud.StoneVessels
