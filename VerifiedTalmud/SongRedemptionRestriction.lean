import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 35a:3. Rabbi Shmuel bar Nahmani transmits in Rabbi Yonatan’s name that song is restricted to wine.
MODEL: Combine that necessary condition with the proposed equivalence of song and redemption. No converse from wine to song is assumed.
-/
namespace Talmud.SongRedemptionRestriction
open Catalog

def test (v : Person) (w s r : Prop) := v=«rabbi-shmuel-b-nahmani» ∧ (((s → w) ∧ (s ↔ r)))

theorem criterion (w r : Prop) :
    (∃ s : Prop, test «rabbi-shmuel-b-nahmani» w s r) ↔ (r → w) := by
  constructor
  · rintro ⟨z,h⟩
    simp [test] at * <;> grind
  · intro h
    refine ⟨r,?_⟩
    simp [test] at * <;> grind

theorem boundary (w : Prop) :
    (∃ r : Prop, test «rabbi-shmuel-b-nahmani» w False r ∧ ¬(w → r)) ↔ w := by
  constructor
  · rintro ⟨z,h⟩
    simp [test] at * <;> grind
  · intro h
    refine ⟨False,?_⟩
    simp [test] at * <;> grind

end Talmud.SongRedemptionRestriction
