import VerifiedTalmud.Catalog

namespace Talmud.CommonReason
open Catalog

/- SOURCE: Jerusalem Rosh Hashanah 2:5:4.
MODELING: Crispus reports three speakers giving different observations.
Read the response to Zeira as mutual endorsement of each speaker’s
reason. Keep Helbo’s court concurrence separate. -/

variable {I R : Type}

def allEndorse (challenger : Person) (offers : I → R) (accepts : I → R → Prop) :=
  challenger = «rav-zera» ∧ ∀ i j, accepts i (offers j)

def common (offers : I → R) (accepts : I → R → Prop) :=
  ∃ j, ∀ i, accepts i (offers j)

theorem mutualSuffices [Nonempty I] (o : I → R) (a : I → R → Prop)
    (h : allEndorse «rav-zera» o a) : common o a := by
  obtain ⟨j⟩ := ‹Nonempty I›
  exact ⟨j,fun i => h.2 i j⟩

theorem oneReasonShort :
    ∃ a : Fin 3 → Fin 3 → Prop, (∀ i, a i i) ∧ common id a ∧ ¬ allEndorse «rav-zera» id a := by
  refine ⟨fun i j => i = j ∨ j = 0,fun _ => .inl rfl,
    ⟨0,fun _ => .inr rfl⟩,?_⟩
  intro h
  have k : (0 : Fin 3) = 1 ∨ (1 : Fin 3) = 0 := h.2 0 1
  exact (by decide : ¬ ((0 : Fin 3) = 1 ∨ (1 : Fin 3) = 0)) k

def account (reporter teacher : Person) (o : Fin 3 → Fin 3) :=
  reporter = «rebbi-crispus» ∧ teacher = «rabbi-yochanan-b-napacha» ∧
    ∀ i j, o i = o j → i = j

theorem distinctGrounds :
    ∃ o, account «rebbi-crispus» «rabbi-yochanan-b-napacha» o ∧
      allEndorse «rav-zera» o (fun _ _ => True) := by
  exact ⟨id,⟨rfl,rfl,fun _ _ h => h⟩,⟨rfl,fun _ _ => trivial⟩⟩

def concur (speaker : Person) (court : Prop) := speaker = «rabbi-helbo» ∧ court

theorem concurrenceIndependent (o : I → R) (a : I → R → Prop)
    (h : allEndorse «rav-zera» o a) :
    ¬ ∀ c : Prop, allEndorse «rav-zera» o a → concur «rabbi-helbo» c := by
  exact fun k => (k False h).2

end Talmud.CommonReason
