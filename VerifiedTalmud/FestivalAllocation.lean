import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 68b:9. Rabbi Eliezer offers a choice of complete allocations. Rabbi Yehoshua divides the day equally.
MODEL: Partition each available day in integral units of devotion and personal enjoyment before considering special days. The pooled comparison does not replace daily observance.
-/
namespace Talmud.FestivalAllocation
open Catalog

def test (v : Person) (study enjoyment : Nat) := (v=«rabbi-eliezer-b-hyrcanus» ∧ (study=0 ∨ enjoyment=0)) ∨ (v=«rabbi-yehoshua-b-hananyah» ∧ study=enjoyment)

theorem exclusive (s e : Nat) :
    test «rabbi-eliezer-b-hyrcanus» s e ∧ test «rabbi-yehoshua-b-hananyah» s e ↔ s+e=0 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> omega

theorem pool (a b c d : Nat) (h : test «rabbi-eliezer-b-hyrcanus» a b) (k : test «rabbi-eliezer-b-hyrcanus» c d) (p : 0<a+b) (q : 0<c+d) :
    test «rabbi-yehoshua-b-hananyah» (a+c) (b+d) ↔ a=d ∧ b=c := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> omega

end Talmud.FestivalAllocation
