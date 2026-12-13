import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 2:1:4. Five acts, separate doubts, one subsequent certainty.
MODEL: count distinct liabilities in one sequence. Follow the stated
exception for a person not subject to a provisional guilt offering.
-/
namespace Talmud.DoubtIntervals
open Catalog

def number (v : Person) (eligible : Prop) (n amount : Nat) :=
  (v = «rabbi-shimon-b-lakish» ∧ eligible ∧ amount=n) ∨
  ((v = «rabbi-yochanan-b-napacha» ∨ v = «rabbi-shimon-b-lakish» ∧ ¬eligible) ∧
    amount=min n 1)

theorem contrast (n : Nat) (e : Prop) :
    (∃ a b, number «rabbi-shimon-b-lakish» e n a ∧
      number «rabbi-yochanan-b-napacha» e n b ∧ a ≠ b) ↔ e ∧ 1<n := by
  constructor
  · rintro ⟨a,b,h,k,d⟩
    simp [number,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at *
    grind
  · rintro ⟨h,k⟩
    exact ⟨n,1,by simp [number,h,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»]; omega⟩

theorem five (a b : Nat) (e : Prop)
    (h : number «rabbi-shimon-b-lakish» e 5 a)
    (k : number «rabbi-yochanan-b-napacha» e 5 b) :
    (a-b=4 ↔ e) ∧ (a=b ↔ ¬e) := by
  simp [number,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at *
  grind

end Talmud.DoubtIntervals
