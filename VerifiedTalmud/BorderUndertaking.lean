import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 114a:3-4. Rav Ashi’s boundary sale case turns on accepting responsibility for all attributable harm.
MODEL: Model scope of an undertaking, not payment. Treat two disjoint classes of potential loss as a finite test universe.
-/
namespace Talmud.BorderUndertaking
open Catalog

def test (v : Person) (risks covered : Nat) := v=«rav-ashi» ∧ risks≤covered

theorem joint (a b x y : Nat) (h : x≤a) (k : y≤b) :
    test «rav-ashi» (a+b) (x+y) ↔ test «rav-ashi» a x ∧ test «rav-ashi» b y := by
  simp [test] at * <;> omega

theorem expansion (a x k : Nat) (h : x≤a) :
    test «rav-ashi» (a+k) x ↔ test «rav-ashi» a x ∧ k=0 := by
  simp [test] at * <;> omega

end Talmud.BorderUndertaking
