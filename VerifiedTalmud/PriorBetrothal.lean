import VerifiedTalmud.Catalog

namespace Talmud.PriorBetrothal
open Catalog

/- SOURCE: Jerusalem Yevamot 6:4:1.
MODELING: The case of Yehoshua and Marta illustrates the distinction
between a prior betrothal and appointment to the high priesthood.
Treat the three stages as strictly ordered instants. A preliminary
levirate declaration is a separate case. -/

def episode (priest bride : Person) (betrothed appointed married : Nat) :=
  priest = «yehoshua-b-gamla» ∧ bride = «marta-the-daughter-of-boethus» ∧
    betrothed < appointed ∧ appointed < married

theorem opportunity (b m : Nat) :
    (∃ a, episode «yehoshua-b-gamla» «marta-the-daughter-of-boethus» b a m) ↔ b+2 ≤ m := by
  constructor
  · rintro ⟨_,_,_,h⟩
    omega
  · intro h
    exact ⟨b+1,rfl,rfl,by omega⟩

theorem fixedAppointment (b a m : Nat)
    (h : episode «yehoshua-b-gamla» «marta-the-daughter-of-boethus» b a m) :
    (∀ t, episode «yehoshua-b-gamla» «marta-the-daughter-of-boethus» b t m → t = a) ↔
      m = b+2 := by
  unfold episode at *
  constructor
  · intro k
    have := k (b+1) ⟨rfl,rfl,by omega⟩
    have := k (m-1) ⟨rfl,rfl,by omega⟩
    omega
  · rintro e t ⟨_,_,g⟩
    omega

def prior (p w : Person) (ordinary : Prop) (b a m : Nat) :=
  episode p w b a m ∧ ordinary

theorem timingInsufficient (b a m : Nat)
    (h : episode «yehoshua-b-gamla» «marta-the-daughter-of-boethus» b a m) :
    ¬ ∃ fixed : Prop, ∀ ordinary,
      fixed ↔ prior «yehoshua-b-gamla» «marta-the-daughter-of-boethus» ordinary b a m := by
  rintro ⟨_,k⟩
  exact ((k False).mp ((k True).mpr ⟨h,trivial⟩)).2

end Talmud.PriorBetrothal
