import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 153a:5. Rabbi Eliezer turns an unknown final day into an argument for daily repentance.
MODEL: A day succeeds if its predecessor was observed. Compare every possible final day in a finite positive horizon.
-/
namespace Talmud.TomorrowRepentance
open Catalog

def test (v : Person) (p : Nat → Prop) (n : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ ∀ d : Nat, d<n → p d

theorem criterion (p : Nat → Prop) (n : Nat) :
    test «rabbi-eliezer-b-hyrcanus» p (n+1) ↔ test «rabbi-eliezer-b-hyrcanus» p n ∧ p n := by
  simp [test] <;> grind

theorem boundary (p : Nat → Prop) (m n : Nat) (q : m<n) (h : ¬p m) :
    ¬test «rabbi-eliezer-b-hyrcanus» p n ∧ ¬test «rabbi-eliezer-b-hyrcanus» p (m+1) := by
  simp [test] at * <;> grind

end Talmud.TomorrowRepentance
