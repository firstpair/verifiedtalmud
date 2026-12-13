import VerifiedTalmud.Catalog

namespace Talmud.SodomYears
open Catalog

/- SOURCE: Shabbat 10b:8–11a:1.
MODELING: Use the passage’s 52-year figure and its reading of the fourteenth year as a boundary that includes the thirteen, not a further fourteen. Arithmetic of the exposition only, without secular dating. -/

def reckoning (king : Person) (total quiet : Nat) :=
  king = «chedorlaomer» ∧ total = 12 + (13+1) + quiet

theorem feasible (t : Nat) :
    (∃ q, reckoning «chedorlaomer» t q) ↔ 26 ≤ t := by
  constructor
  · rintro ⟨q,_,h⟩
    omega
  · intro h
    exact ⟨t-26,rfl,by omega⟩

theorem doubled (t q : Nat) (h : reckoning «chedorlaomer» t q) :
    t = q+q ↔ t = 52 := by
  unfold reckoning at h
  omega

theorem residual (q : Nat) :
    reckoning «chedorlaomer» 52 q ↔ q = 26 := by
  simp [reckoning]
  omega

theorem doubleCount (t q wrong : Nat) (h : reckoning «chedorlaomer» t q)
    (bad : t = 12 + 13 + 14 + wrong) : q = wrong + 13 := by
  unfold reckoning at h
  omega

end Talmud.SodomYears
