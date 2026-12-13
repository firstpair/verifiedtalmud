import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 21a:5-6. Menaḥem bar Yose compares a commandment to a temporary lamp and Torah to enduring light.
MODEL: Use a finite arbitrary duration for the lamp and a common starting point. The imagery concerns merit alone.
-/
namespace Talmud.LightBeyondLamp
open Catalog

def test (v : Person) (torah : Prop) (start duration now : Nat) := v=«rabbi-menahem-b-r-yose» ∧ start≤now ∧ (torah ∨ now<start+duration)

theorem criterion (s d n : Nat) :
    test «rabbi-menahem-b-r-yose» True s d n ∧ ¬test «rabbi-menahem-b-r-yose» False s d n ↔ s+d≤n := by
  simp [test] at * <;> grind

theorem boundary (s d : Nat) :
    ¬(∀ t, test «rabbi-menahem-b-r-yose» True s d t → test «rabbi-menahem-b-r-yose» False s d t) := by
  intro h
  have := h (s+d) (by simp [test])
  simp [test] at this

end Talmud.LightBeyondLamp
