import VerifiedTalmud.Catalog

namespace Talmud.ArkCoverHeight
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:1:19–20.
MODELING: Measure vertical lengths in half handbreadths and cubits by whole handbreadths. For an ark one and a half cubits tall, distinguish the stated one-handbreadth cover from Rav Aha bar Yaakov's lower bound. -/

def assembly (cubit : Nat) (arkHalf : Nat) (coverHalf : Nat) (totalHalf : Nat) := arkHalf=3*cubit ∧ totalHalf=arkHalf+coverHalf

def lower (p : Person) (coverHalf : Nat) := p=«rav-aha-b-yaakov» ∧ 2≤coverHalf

theorem cubitDependency (cubit : Nat) (arkHalf : Nat) (coverHalf : Nat) (totalHalf : Nat) : assembly cubit arkHalf coverHalf totalHalf → coverHalf=2 → (totalHalf=20 ↔ cubit=6) := by
  unfold assembly at *
  grind

theorem smallerCubit (cubit : Nat) (arkHalf : Nat) (coverHalf : Nat) (totalHalf : Nat) : assembly cubit arkHalf coverHalf totalHalf → lower «rav-aha-b-yaakov» coverHalf → cubit=5 → (20≤totalHalf ↔ 2+3≤coverHalf) := by
  unfold assembly lower at *
  grind

end Talmud.ArkCoverHeight
