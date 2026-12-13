import VerifiedTalmud.Catalog

namespace Talmud.CourtyardGift
open Catalog

/- SOURCE: Nedarim 9b:1–3.
MODELING: Consider only misuse during transport before arrival. A consecration at the courtyard boundary closes the travel interval. No claim about every risk after arrival. -/

def practice (p : Person) (arrive consecrate : Nat) :=
  p = «hillel» ∧ consecrate = arrive

def exposed (start stop : Nat) := ∃ t, start ≤ t ∧ t < stop

theorem characterizes (a c : Nat) (h : c ≤ a) :
    practice «hillel» a c ↔ ¬ exposed c a := by
  constructor
  · rintro ⟨_,rfl⟩ ⟨t,x,y⟩
    omega
  · intro e
    refine ⟨rfl,?_⟩
    by_cases l : c < a
    · exact False.elim (e ⟨c,Nat.le_refl _,l⟩)
    · omega

theorem earlier (a c d : Nat) (h : practice «hillel» a c) (before : d < c) :
    exposed d a ∧ ¬ exposed c a := by
  have e := h.2
  exact ⟨⟨d,Nat.le_refl _,by omega⟩, (characterizes _ _ (Nat.le_of_eq h.2)).mp h⟩

theorem delayed (a c d : Nat) (h : practice «hillel» a c) :
    exposed c (a+d) ↔ 0 < d := by
  rw [h.2]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun l => ⟨a,Nat.le_refl _,by omega⟩

end Talmud.CourtyardGift
