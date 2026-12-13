import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 49a:1-4. Rabbi Yishmael uses the injured party’s best land with a fallback to the payer’s best. Rabbi Akiva uses the payer’s best.
MODEL: The payer holds only low and high grades. Compare the stated equality and below-target cases only.
-/
namespace Talmud.FieldBenchmarks
open Catalog

def test (v : Person) (low high target : Nat) := if v=«rabbi-yishmael-b-elisha» ∧ low=target then low else high

theorem distinguish (a b c : Nat) (h : a<b) :
    test «rabbi-yishmael-b-elisha» a b c<test «rabbi-akiva» a b c ↔ a=c := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem fallback (a b c : Nat) (h : a<c) :
    test «rabbi-yishmael-b-elisha» a b c=test «rabbi-akiva» a b c ∧ test «rabbi-yishmael-b-elisha» a b c=b := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.FieldBenchmarks
