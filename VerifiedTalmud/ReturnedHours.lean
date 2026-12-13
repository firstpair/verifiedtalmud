import VerifiedTalmud.Catalog

namespace Talmud.ReturnedHours
open Catalog
set_option autoImplicit false

/- A two-day accounting model for the narrative of the returned hours. -/
def signs (first second : Person) (usual short long lost : Nat) :=
  first = «ahaz» ∧ second = «hezekiah» ∧ short + lost = usual ∧ long = usual + lost

theorem conservation (u s l d : Nat) (h : signs «ahaz» «hezekiah» u s l d) :
    s+l = 2*u ∧ l-s = 2*d := by
  obtain ⟨_,_,a,b⟩ := h
  omega

theorem recover (s l : Nat) :
    (∃ u d, signs «ahaz» «hezekiah» u s l d) ↔ s ≤ l ∧ (l-s)%2 = 0 := by
  constructor
  · rintro ⟨u,d,h⟩
    obtain ⟨_,_,a,b⟩ := h
    omega
  · intro h
    exact ⟨s+(l-s)/2,(l-s)/2,rfl,rfl,by omega⟩

theorem inquiry (s l u d : Nat)
    (h : signs «ahaz» «hezekiah» u s l d) (short : s = 2) (returned : d = 10) :
    u = 12 ∧ l = 22 ∧ s+l = 24 := by
  obtain ⟨_,_,a,b⟩ := h
  omega

/- Slots in a proposed greeting. The king addressed is Hezekiah. -/
def draft (issuer addressee : Person) (king city divine : Nat) :=
  issuer = «merodach-baladan» ∧ addressee = «hezekiah» ∧ king < city ∧ city < divine

def correction (scribe : Person) (king city divine : Nat) :=
  scribe = «nebuchadnezzar» ∧ divine < city ∧ city < king

theorem reversal (k c d : Nat) (h : draft «merodach-baladan» «hezekiah» k c d) :
    ¬correction «nebuchadnezzar» k c d ∧ correction «nebuchadnezzar» d c k := by
  obtain ⟨_,_,a,b⟩ := h
  exact ⟨fun x => Nat.lt_asymm b x.2.1,rfl,a,b⟩

theorem objection_weaker (k c d : Nat)
    (h : draft «merodach-baladan» «hezekiah» k c d) :
    ∃ x y z, z < x ∧ z < y ∧ ¬correction «nebuchadnezzar» x y z := by
  obtain ⟨_,_,a,b⟩ := h
  exact ⟨c,d,k,a,Nat.lt_trans a b,fun e => Nat.lt_asymm b e.2.2⟩

end Talmud.ReturnedHours
