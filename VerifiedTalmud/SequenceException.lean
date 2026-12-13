import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 81b:4-6. Reish Lakish qualifies the Rabbis’ ruling by whether the competing liability occurs at the second stage.
MODEL: Use exactly one competing event in each pair and compare the order-sensitive count with an unqualified count.
-/
namespace Talmud.SequenceException
open Catalog

def test (v : Person) (first second : Nat) := if v=«rabbi-shimon-b-lakish» then first else first+second

theorem recover (a b n : Nat) (h : a+b=n) :
    n-test «rabbi-shimon-b-lakish» a b=b ∧ (test «rabbi-shimon-b-lakish» a b=n ↔ b=0) := by
  simp [test] at * <;> omega

theorem switch (a b : Nat) :
    test «rabbi-shimon-b-lakish» a b+test «rabbi-shimon-b-lakish» b a=a+b ∧ (test «rabbi-shimon-b-lakish» a b=test «rabbi-shimon-b-lakish» b a ↔ a=b) := by
  simp [test] at * <;> omega

end Talmud.SequenceException
