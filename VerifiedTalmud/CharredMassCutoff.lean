import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 68b:5-6. Rabbi Elazar son of Rabbi Shimon stops garment impurity at loss of form.
MODEL: Assume the active interval starts before charring. Compare with the anonymous cutoff at ash and order the two events.
-/
namespace Talmud.CharredMassCutoff
open Catalog

def test (v : Person) (c a t : Nat) := v=«rabbi-elazar-b-shimon» ∧ (c≤a ∧ t<c)

theorem criterion (c a t : Nat) (q : c≤a) :
    t<a ∧ ¬test «rabbi-elazar-b-shimon» c a t ↔ c≤t ∧ t<a := by
  simp [test] at * <;> grind

theorem boundary (c a : Nat) (q : c≤a) :
    (∀ t, test «rabbi-elazar-b-shimon» c a t ↔ t<a) ↔ c=a := by
  simp [test, q]
  constructor
  · intro h
    specialize h c
    omega
  · grind

end Talmud.CharredMassCutoff
