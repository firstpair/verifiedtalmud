import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 2:5:4. Rabbi Yonatan distinguishes an initially present status from onset disclosed during an ongoing interval.
MODEL: Yonatan records the unqualified name in this passage, without identifying him with any other bearer. Test the coverage of the two scriptural readings on an abstract time interval with immediate separation at disclosure, without prescribing conduct.
-/
namespace Talmud.OnsetDuringInterval
open Catalog

def test (v : Person) (r : Prop) (s e t : Nat) := v=«rabbi-yonatan» ∧ (s≤e ∧ (t≤s ∨ r ∧ t≤e))

theorem criterion (s e t : Nat) :
    test «rabbi-yonatan» True s e t ∧ ¬test «rabbi-yonatan» False s e t ↔ s<t ∧ t≤e := by
  simp [test] at * <;> grind

theorem boundary (s t : Nat) (h : s<t) :
    test «rabbi-yonatan» True s t t ∧ ¬test «rabbi-yonatan» False s t t ∧ ¬test «rabbi-yonatan» True s (t-1) t := by
  simp [test] at * <;> grind

end Talmud.OnsetDuringInterval
