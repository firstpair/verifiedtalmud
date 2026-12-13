import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 6:2:2. Rabbi Yoḥanan lets the first taker acquire. Reish Lakish treats the abandonment as mistaken.
MODEL: Model the first claimant to the ox after corrected testimony. Compare with an independently valid abandonment, assuming a unique earliest time.
-/
namespace Talmud.MistakenAbandonment
open Catalog

def test (v : Person) (mistake : Prop) (claim rival : Nat) := claim<rival ∧ (v=«rabbi-yochanan-b-napacha» ∨ (v=«rabbi-shimon-b-lakish» ∧ ¬mistake))

theorem criterion (m : Prop) (c r : Nat) :
    test «rabbi-yochanan-b-napacha» m c r ∧ ¬test «rabbi-shimon-b-lakish» m c r ↔ m ∧ c<r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (m : Prop) (c r : Nat) :
    (test «rabbi-shimon-b-lakish» m c r ∨ test «rabbi-shimon-b-lakish» m r c) ↔ ¬m ∧ c≠r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.MistakenAbandonment
