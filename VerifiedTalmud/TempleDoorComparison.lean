import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 53a:17. Rabbi Yoḥanan compares generations to two Temple doorways and a needle’s eye.
MODEL: Use only the two rectangular doorways, with dimensions supplied in the English expansion. Scale lengths in common positive units. No numerical claim about learning.
-/
namespace Talmud.TempleDoorComparison
open Catalog

def test (v : Person) (scale early later : Nat) := v=«rabbi-yochanan-b-napacha» ∧ scale>0 ∧ early=20*scale*(40*scale) ∧ later=10*scale*(20*scale)

theorem criterion (s e l : Nat) (h : test «rabbi-yochanan-b-napacha» s e l) :
    e=4*l := by
  rcases h with ⟨_,_,rfl,rfl⟩
  ac_rfl

theorem boundary (s e l : Nat) (h : test «rabbi-yochanan-b-napacha» s e l) :
    e-l=3*l := by
  have x := criterion s e l h
  omega

end Talmud.TempleDoorComparison
