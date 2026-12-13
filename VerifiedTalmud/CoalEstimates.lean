import VerifiedTalmud.Catalog

namespace Talmud.CoalEstimates
open Catalog

/- SOURCE: Zevachim 58a:12–13.
MODELING: Zeira locates an earlier text giving approximate fuel volumes. Use integer nominal estimates, not equality of actual volumes or an independent proof of altar location. -/

def estimate (reader : Person) (weekday sabbath total : Nat) :=
  reader = «rav-zera» ∧ total = 5*weekday+8*sabbath

theorem possible (days total : Nat) :
    (∃ w s, w+s = days ∧ estimate «rav-zera» w s total) ↔
    5*days ≤ total ∧ total ≤ 8*days ∧ (total-5*days)%3 = 0 := by
  constructor
  · rintro ⟨w,s,h,_,k⟩
    omega
  · intro h
    let s := (total-5*days)/3
    exact ⟨days-s,s,by unfold s; omega,rfl,by unfold s; omega⟩

theorem recover {w s t} (h : estimate «rav-zera» w s t) :
    (t-5*(w+s))/3 = s ∧ (8*(w+s)-t)/3 = w := by
  unfold estimate at h
  omega

theorem weekly (n t : Nat) :
    estimate «rav-zera» (6*n) n t ↔ t = 38*n := by
  simp only [estimate,true_and]
  omega

end Talmud.CoalEstimates
