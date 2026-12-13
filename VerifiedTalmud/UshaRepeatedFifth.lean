import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 4:8:7. Resh Lakish reports a fifth of assets for good deeds and a question asks whether this is annual.
MODEL: Compare two exact fifths on a diminishing pool with two on a fixed original base. Assume no other gains or losses and leave recurrence open.
-/
namespace Talmud.UshaRepeatedFifth
open Catalog

def test (v : Person) (assets first second : Nat) := v=«rabbi-shimon-b-lakish» ∧ assets=5*first ∧ assets=first+5*second

theorem criterion (a f s : Nat) (_h : test «rabbi-shimon-b-lakish» a f s) :
    25*(f+s)=9*a ∧ 25*(a-(f+s))=16*a := by
  simp [test] at * <;> grind

theorem boundary (a f s : Nat) (_h : test «rabbi-shimon-b-lakish» a f s) :
    25*(2*f-(f+s))=a ∧ (f=s ↔ a=0) := by
  simp [test] at * <;> grind

end Talmud.UshaRepeatedFifth
