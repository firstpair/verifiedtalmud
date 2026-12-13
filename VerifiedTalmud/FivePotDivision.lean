import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 15b:10. Rabbi Yehoshua reports separate liability for five pots of one offering in one lapse.
MODEL: Assume a qualifying portion from each. Compare distinct pots with one common count, without adjudicating further analogies.
-/
namespace Talmud.FivePotDivision
open Catalog

def test (v : Person) (a b n : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ (a+b=5 ∧ n=a+b)

theorem criterion (a b n : Nat) (h : test «rabbi-yehoshua-b-hananyah» a b n) :
    n-1=4 ∧ b=5-a := by
  simp [test] at * <;> grind

theorem boundary (a b n k : Nat) (h : test «rabbi-yehoshua-b-hananyah» a b n) (q : k≤b) :
    test «rabbi-yehoshua-b-hananyah» (a+k) (b-k) n := by
  simp [test] at * <;> grind

end Talmud.FivePotDivision
