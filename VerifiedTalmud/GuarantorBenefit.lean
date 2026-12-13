import VerifiedTalmud.Catalog

namespace Talmud.GuarantorBenefit
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 10:9:1.
MODELING: Model the collusive route described in the Mishnah as requiring payment by the guarantor, reunion and renewed benefit. Assume the vow is kept. Conventional later Rabban Shimon ben Gamliel identification. Model no other motives or transactions. -/

def route (paid reunite benefit : Prop) := paid ∧ reunite ∧ benefit
def complies (p : Person) (vow benefit : Prop) :=
  p = «rabban-shimon-b-gamliel-(ii)» ∧ (vow → ¬ benefit)

theorem blocks (pay back gain : Prop)
    (h : complies «rabban-shimon-b-gamliel-(ii)» True gain) :
    ¬ route pay back gain := by
  exact fun k => h.2 trivial k.2.2

theorem exactly (p r v : Prop) :
    (∃ b, complies «rabban-shimon-b-gamliel-(ii)» v b ∧ route p r b) ↔ p ∧ r ∧ ¬ v := by
  constructor
  · rintro ⟨b,h,x,y,z⟩
    exact ⟨x,y,fun t => h.2 t z⟩
  · rintro ⟨x,y,z⟩
    exact ⟨True,⟨rfl,fun a => (z a).elim⟩,x,y,trivial⟩

theorem reunion :
    ∃ p r b, p ∧ r ∧ complies «rabban-shimon-b-gamliel-(ii)» True b ∧ ¬ route p r b := by
  exact ⟨True,True,False,trivial,trivial,⟨rfl,fun _ => id⟩,by simp [route]⟩

end Talmud.GuarantorBenefit
