import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 32a:7. Rabbi Eliezer son of Rabbi Yose the Galilean places the lone favorable plea inside one angel’s own assessment.
MODEL: Test the precise one-in-a-thousand example against a hypothetical majority test. Replication is arithmetic only.
-/
namespace Talmud.AngelPlea
open Catalog

def plea (v : Person) (good bad : Nat) :=
  v=«rabbi-eliezer-b-r-yose-hagelili» ∧ good=1 ∧ good+bad=1000

theorem outvoted (g b : Nat) (h : plea «rabbi-eliezer-b-r-yose-hagelili» g b) :
    b-g=998 ∧ ¬(2*g≥g+b) := by
  unfold plea at h; omega

theorem copies (g b k : Nat) (h : plea «rabbi-eliezer-b-r-yose-hagelili» g b) (p : 0<k) :
    0<g*k ∧ g*k<b*k ∧ (b*k+g*k)=1000*k := by
  unfold plea at h; have x : g=1 := by omega
  have y : b=999 := by omega
  rw [x,y]; omega

end Talmud.AngelPlea
