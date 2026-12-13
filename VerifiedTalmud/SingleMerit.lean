import VerifiedTalmud.Catalog

namespace Talmud.SingleMerit
open Catalog

/- SOURCE: Makkot 23a:20.
MODELING: Represent Hananiah ben Gamliel’s a fortiori comparison by an ordered scale and a common sufficiency threshold. This is an abstract test of the inference, with no numerical claim about souls or accumulated actions. -/

def comparison (p : Person) (loss gain : Nat) :=
  p = «rabbi-hananiah-b-gamaliel» ∧ ∀ t : Nat, t ≤ loss → t ≤ gain

theorem minimalPremise (loss gain : Nat) :
    comparison «rabbi-hananiah-b-gamaliel» loss gain ↔ loss ≤ gain := by
  constructor
  · exact fun h => h.2 loss (Nat.le_refl _)
  · exact fun h => ⟨rfl,fun _ a => Nat.le_trans a h⟩

theorem failure (loss gain : Nat) :
    ¬comparison «rabbi-hananiah-b-gamaliel» loss gain ↔
      ∃ t : Nat, 0 < t ∧ t ≤ loss ∧ ¬t ≤ gain := by
  rw [minimalPremise]
  constructor
  · exact fun h => ⟨gain+1,by omega,by omega,by omega⟩
  · rintro ⟨_,_,_,_⟩
    omega

theorem strictReverse (loss gain : Nat) :
    (comparison «rabbi-hananiah-b-gamaliel» loss gain ∧
      ¬comparison «rabbi-hananiah-b-gamaliel» gain loss) ↔ loss < gain := by
  rw [minimalPremise,minimalPremise]
  omega

end Talmud.SingleMerit
