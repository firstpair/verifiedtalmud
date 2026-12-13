import VerifiedTalmud.Catalog

namespace Talmud.GoldPledge
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 6:4:6.
MODELING: Eleazar restricts the denar minimum to a coin specification. Compare only the explicitly allowed hook with that minimum. No assumed actual hook weight or value. -/

def meets (speaker : Person) (coin hook : Prop) (amount denar : Nat) :=
  speaker = «rabbi-elazar-b-pedat» ∧
  (denar ≤ amount ∨ (¬ coin ∧ hook))

theorem gap (c h : Prop) (a d : Nat) :
    meets «rabbi-elazar-b-pedat» c h a d ∧ a < d ↔ ¬ c ∧ h ∧ a < d := by
  by_cases t : a < d
  · simp [meets,t,Nat.not_le.mpr t]
  · simp [t]

theorem threshold (a d : Nat) :
    meets «rabbi-elazar-b-pedat» False True a d ∧
    ¬ meets «rabbi-elazar-b-pedat» True True a d ↔ a < d := by
  simp [meets]

theorem positiveExample (d : Nat) :
    (∃ a, 0 < a ∧ meets «rabbi-elazar-b-pedat» False True a d ∧
      ¬ meets «rabbi-elazar-b-pedat» True True a d) ↔ 1 < d := by
  simp only [threshold]
  constructor
  · rintro ⟨a,h⟩
    omega
  · exact fun e => ⟨1,by decide,e⟩

end Talmud.GoldPledge
