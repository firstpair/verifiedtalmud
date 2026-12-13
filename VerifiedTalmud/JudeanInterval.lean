import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 145b:12. Rabbi Yehuda reads the verse as a fifty-two-year absence of travelers in Judea.
MODEL: Test chronological compatibility within a half-open interval. Do not assign a historical start date.
-/
namespace Talmud.JudeanInterval
open Catalog

def test (v : Person) (start observed : Nat) := v=«rabbi-yehudah-b-ilai» ∧ start≤observed ∧ observed<start+52

theorem criterion (a b s : Nat) (h : test «rabbi-yehudah-b-ilai» s a) (k : test «rabbi-yehudah-b-ilai» s b) :
    b-a≤51 ∧ (b-a=51 ↔ a=s ∧ b=s+51) := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (q : a≤b) :
    (∃ s, test «rabbi-yehudah-b-ilai» s a ∧ test «rabbi-yehudah-b-ilai» s b) ↔ b-a<52 := by
  constructor
  · rintro ⟨s,h,k⟩
    simp [test] at * <;> omega
  · intro k
    exact ⟨a,by simp [test] <;> omega⟩

end Talmud.JudeanInterval
