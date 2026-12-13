import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 48b:3. Eliezer permits the Sabbath insertion in consolation, the land blessing or the Yavne blessing. The Sages require consolation.
MODEL: Index the four blessings as in the opening list. Test location of one insertion only.
-/
namespace Talmud.SabbathGracePlacement
open Catalog

def test (v : Person) (strict : Prop) (position : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (position=3 ∨ ¬strict ∧ (position=2 ∨ position=4))

theorem criterion (p : Nat) :
    test «rabbi-eliezer-b-hyrcanus» False p ∧ ¬test «rabbi-eliezer-b-hyrcanus» True p ↔ p=2 ∨ p=4 := by
  simp [test] at * <;> grind

theorem boundary (p : Nat) :
    test «rabbi-eliezer-b-hyrcanus» False p ∧ test «rabbi-eliezer-b-hyrcanus» False (p+2) ↔ test «rabbi-eliezer-b-hyrcanus» True (p+1) := by
  simp [test] at * <;> grind

end Talmud.SabbathGracePlacement
