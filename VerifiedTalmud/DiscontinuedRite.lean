import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 9:9:1-2. Rabban Yoḥanan ben Zakkai discontinued the rite. The Gemara distinguishes collective and individual conditions.
MODEL: Use only necessary screens for applicability. Abolition remains effective irrespective of later individual circumstances.
-/
namespace Talmud.DiscontinuedRite
open Catalog

def test (v : Person) (abolition now : Nat) (community individual : Prop) := v=«rabban-yochanan-b-zakkai» ∧ now<abolition ∧ community ∧ individual

theorem criterion (a t : Nat) (c i : Prop) :
    (¬test «rabban-yochanan-b-zakkai» a t c i ∧ test «rabban-yochanan-b-zakkai» a t True True) ↔ t<a ∧ (¬c ∨ ¬i) := by
  simp [test] at * <;> grind

theorem boundary (a t k : Nat) (c i : Prop) (_h : test «rabban-yochanan-b-zakkai» a t c i) :
    ¬test «rabban-yochanan-b-zakkai» a (t+k) True True ↔ a-t≤k := by
  simp [test] at * <;> grind

end Talmud.DiscontinuedRite
