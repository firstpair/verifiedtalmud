import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 15a:2-3. Rav allows the seventieth day to count toward both terms.
MODEL: At day seventy assume thirty more days to finish the interrupted hundred. Count the distinct days needed for seventy credited, a thirty-day term and the final thirty. A switch tests one shared day against no sharing.
-/
namespace Talmud.SeventiethDayCredit
open Catalog

def test (v : Person) (d : Prop) (n : Nat) := v=«rav» ∧ ((d ∧ n+1=70+30+30) ∨ (¬d ∧ n=70+30+30))

theorem criterion (n m : Nat) (h : test «rav» True n) (p : test «rav» False m) :
    n+1=m ∧ n-100=29 := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) (n : Nat) (h : test «rav» d n) :
    (n<130 ↔ d) ∧ 129≤n := by
  simp [test] at * <;> grind

end Talmud.SeventiethDayCredit
