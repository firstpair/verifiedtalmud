import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 133b:9-10. The Sages require continuity in replacing the showbread. Yose accepts removal before placement.
MODEL: Compare a completed exchange in a single service with or without overlap. No unrestricted delay between services is inferred.
-/
namespace Talmud.TableReplacementPause
open Catalog

def test (v : Person) (strict : Prop) (remove place finish : Nat) := v=«rabbi-yose-b-chalafta» ∧ remove≤finish ∧ place≤finish ∧ (strict → place≤remove)

theorem criterion (r p f : Nat) :
    test «rabbi-yose-b-chalafta» False r p f ∧ ¬test «rabbi-yose-b-chalafta» True r p f ↔ r<p ∧ p≤f := by
  simp [test] at * <;> grind

theorem boundary (r p f k : Nat) (_h : test «rabbi-yose-b-chalafta» False r p f) (_k : k≤p) :
    test «rabbi-yose-b-chalafta» True r (p-k) f ↔ p-r≤k := by
  simp [test] at * <;> grind

end Talmud.TableReplacementPause
