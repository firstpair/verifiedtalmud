import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 2:9:4. Reish Lakish’s view is explained by Bar Kappara’s report about distinct classes of sanctified pieces.
MODEL: Illustrate the combination issue by three contributions below a shared threshold t when taken separately but reaching it jointly. No numerical threshold or universal reason for the rulings is asserted.
-/
namespace Talmud.DistinctProhibitionsAggregate
open Catalog

def test (v w : Person) (a b c t : Nat) := v=«rabbi-shimon-b-lakish» ∧ w=«bar-kappara» ∧ (a<t ∧ b<t ∧ c<t ∧ t≤a+b+c)

theorem criterion (a b c t : Nat) :
    test «rabbi-shimon-b-lakish» «bar-kappara» a b c t ↔ max a (max b c)<t ∧ t≤a+b+c := by
  simp [test,«rabbi-shimon-b-lakish»,«bar-kappara»] at * <;> grind

theorem boundary (a b c t : Nat) (q : test «rabbi-shimon-b-lakish» «bar-kappara» a b c t) (h : a+b<t) :
    test «rabbi-shimon-b-lakish» «bar-kappara» a b (t-(a+b)) t ∧ 0<t-(a+b) ∧ t-(a+b)≤c := by
  simp [test,«rabbi-shimon-b-lakish»,«bar-kappara»] at * <;> grind

end Talmud.DistinctProhibitionsAggregate
