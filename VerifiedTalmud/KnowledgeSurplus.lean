import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 26a:19-20. Rabbi Zeira cites three mentions of knowledge. The reply challenges whether any is available for an additional inference.
MODEL: Track the numerical precondition for a spare mention across individual, ruler and community. No conclusion about later rebuttals.
-/
namespace Talmud.KnowledgeSurplus
open Catalog

def test (v : Person) (needed : Nat) := v=«rav-zera» ∧ needed<3

theorem need (n : Nat) (h : n≤3) :
    ¬test «rav-zera» n ↔ n=3 := by
  simp [test] at * <;> omega

theorem sensitivity (n : Nat) :
    (test «rav-zera» n ∧ ¬test «rav-zera» (n+1)) ↔ n=2 := by
  simp [test] at * <;> omega

end Talmud.KnowledgeSurplus
