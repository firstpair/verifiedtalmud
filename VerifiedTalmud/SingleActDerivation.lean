import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 7:9:3. Rabbi Shimon ben Elazar groups three enumerated rites in a single lapse yet accepts separate liability in a contrasting case.
MODEL: Compare the grouped trio with counting the same number separately. Use independent repetitions in distinct lapses, without resolving the precise scope of the second example.
-/
namespace Talmud.SingleActDerivation
open Catalog

def test (v : Person) (g n : Nat) := v=«rabbi-shimon-b-elazar» ∧ (n=3*g)

theorem criterion (g n : Nat) (h : test «rabbi-shimon-b-elazar» g n) :
    n-g=2*g ∧ (n=g ↔ g=0) := by
  simp [test] at * <;> grind

theorem boundary (g n k : Nat) (h : test «rabbi-shimon-b-elazar» g n) (q : k≤g) :
    test «rabbi-shimon-b-elazar» (g-k) (n-3*k) ∧ (n-3*k)+k=n-2*k := by
  simp [test] at * <;> grind

end Talmud.SingleActDerivation
