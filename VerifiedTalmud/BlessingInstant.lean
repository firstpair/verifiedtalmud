import VerifiedTalmud.Catalog

namespace Talmud.BlessingInstant
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:3:6.
MODELING: Yohanan’s immediately before and Huna’s during, restricted to ordinary commandments. One tick denotes the preceding opportunity. -/

def beforeAct (p : Person) (moment : Nat) (beginning : Nat) := p=«rabbi-yochanan-b-napacha» ∧ moment+1=beginning

def during (p : Person) (moment : Nat) (beginning : Nat) (finish : Nat) := p=«rav-huna» ∧ beginning≤moment ∧ moment≤finish

theorem disjointTimes (moment : Nat) (beginning : Nat) (finish : Nat) : beforeAct «rabbi-yochanan-b-napacha» moment beginning → ¬during «rav-huna» moment beginning finish := by
  unfold beforeAct during at *
  grind

theorem oneStep (moment : Nat) (beginning : Nat) (finish : Nat) : beforeAct «rabbi-yochanan-b-napacha» moment beginning → (during «rav-huna» (moment+1) beginning finish ↔ beginning≤finish) := by
  unfold beforeAct during at *
  grind

end Talmud.BlessingInstant
