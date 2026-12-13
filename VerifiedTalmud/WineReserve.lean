import VerifiedTalmud.Catalog

namespace Talmud.WineReserve
open Catalog

/- SOURCE: Jerusalem Talmud Demai 7:2:4.
MODELING: Formalize the objection in terms of a possible loss between drinking and separation. Take Jacob bar Idi’s on-the-spot cup as eliminating that interval. This is one temporal reading of על אתר, not a probability estimate. -/

def objection (p : Person) (drink separate : Nat) :=
  (p = «rabbi-yose-b-chalafta» ∨ p = «shimon-bar-yochai») ∧
    ∃ loss, drink ≤ loss ∧ loss < separate
def cup (p : Person) (drink separate : Nat) :=
  p = «rabbi-yaakov-b-idi» ∧ drink = separate

theorem onSpot (d s : Nat) (order : d ≤ s) :
    cup «rabbi-yaakov-b-idi» d s ↔ ¬ objection «rabbi-yose-b-chalafta» d s := by
  constructor
  · rintro ⟨_,h⟩ ⟨_,t,_,_⟩
    omega
  · intro h
    refine ⟨rfl,?_⟩
    by_cases a : d < s
    · exact False.elim (h ⟨Or.inl rfl,d,Nat.le_refl _,a⟩)
    · omega

theorem delay (d s k : Nat) (h : cup «rabbi-yaakov-b-idi» d s) :
    objection «shimon-bar-yochai» d (s+k) ↔ 0 < k := by
  have e := h.2
  constructor
  · rintro ⟨_,t,_,_⟩
    omega
  · exact fun a => ⟨Or.inr rfl,d,Nat.le_refl _,by omega⟩

end Talmud.WineReserve
