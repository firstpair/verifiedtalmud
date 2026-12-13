import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 22a:10. Resh Lakish's two branches, followed by Jeremiah's cooking objection in 22a:11.
MODEL: Strict majorities of additive amounts only. Treat revival as the proposed rationale, without deciding its validity.
-/
namespace Talmud.BrineMajorities
open Catalog

def covered (v : Person) (w b : Nat) (contact : Prop) :=
  v = «rabbi-shimon-b-lakish» ∧ ((b < w ∧ contact) ∨ w < b)

def crosses (v : Person) (w b more : Nat) :=
  v = «rabbi-yirmeyah» ∧ w < b ∧ b < w+more

theorem gap (w b : Nat) :
    covered «rabbi-shimon-b-lakish» w b True ↔ w ≠ b := by
  simp [covered]; omega

theorem leastAddition (w b x : Nat) (h : w < b) :
    crosses «rabbi-yirmeyah» w b x ↔ b-w+1 ≤ x := by
  simp [crosses]; omega

theorem parity (w b : Nat) (h : w < b) :
    covered «rabbi-shimon-b-lakish» w b False ∧
      ¬ covered «rabbi-shimon-b-lakish» (w+(b-w)) b True ∧
      crosses «rabbi-yirmeyah» w b (b-w+1) := by
  simp [covered, crosses]; omega

end Talmud.BrineMajorities
