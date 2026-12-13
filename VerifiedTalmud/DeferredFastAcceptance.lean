import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 8b:9-10. Rabbi Zeira invokes Daniel’s hearing from the first day to separate accepting a fast from later observance.
MODEL: Place acceptance during the prohibition, the first permitted day later, and actual observance no earlier than that day. The cited analogy dates hearing to acceptance, without promising a result.
-/
namespace Talmud.DeferredFastAcceptance
open Catalog

def test (v w : Person) (a r p : Nat) := v=«rav-zera» ∧ w=«daniel» ∧ (a<r ∧ r≤p)

theorem criterion (a r p : Nat) (h : test «rav-zera» «daniel» a r p) :
    0<p-a ∧ p-a=(r-a)+(p-r) := by
  simp [test,«rav-zera»,«daniel»] at * <;> grind

theorem boundary (a r p : Nat) (h : test «rav-zera» «daniel» a r p) :
    (test «rav-zera» «daniel» a r (p-1) ↔ r<p) ∧ ¬test «rav-zera» «daniel» a r a := by
  simp [test,«rav-zera»,«daniel»] at * <;> grind

end Talmud.DeferredFastAcceptance
