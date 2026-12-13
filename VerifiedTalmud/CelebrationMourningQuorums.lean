import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 8b:3. Yoḥanan includes bridegrooms and excludes mourners in their respective quorums of ten.
MODEL: Compare identical attendance with different roles, assuming the occasion qualifies including fresh faces where necessary.
-/
namespace Talmud.CelebrationMourningQuorums
open Catalog

def test (v : Person) (marriage : Prop) (others principals : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (10≤others ∨ marriage ∧ 10≤others+principals)

theorem criterion (o p : Nat) :
    test «rabbi-yochanan-b-napacha» True o p ∧ ¬test «rabbi-yochanan-b-napacha» False o p ↔ o<10 ∧ 10-o≤p := by
  simp [test] at * <;> grind

theorem boundary (o p k : Nat) (_h : test «rabbi-yochanan-b-napacha» True o p) (_l : k≤p) :
    test «rabbi-yochanan-b-napacha» False (o+k) (p-k) ↔ 10-o≤k := by
  simp [test] at * <;> grind

end Talmud.CelebrationMourningQuorums
