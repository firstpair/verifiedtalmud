import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 18b:24. Yehuda allows writing personal phylacteries and mezuzot against the opening prohibition on festival writing.
MODEL: In a mixed workload count needed personal phylacteries and mezuzot as eligible and all scroll corrections and unrelated orders as excluded. Assume each task may be assessed separately.
-/
namespace Talmud.FestivalWritingExceptions
open Catalog

def test (v : Person) (phylacteries mezuzot corrections other eligible total : Nat) := v=«rabbi-yehudah-b-ilai» ∧ eligible=phylacteries+mezuzot ∧ total=eligible+corrections+other

theorem criterion (p m c o e t : Nat) (_h : test «rabbi-yehudah-b-ilai» p m c o e t) :
    e=t ↔ c=0 ∧ o=0 := by
  simp [test] at * <;> grind

theorem boundary (p m c o e t : Nat) (_h : test «rabbi-yehudah-b-ilai» p m c o e t) (k : Nat) :
    e+k=t ↔ k=c+o := by
  simp [test] at * <;> grind

end Talmud.FestivalWritingExceptions
