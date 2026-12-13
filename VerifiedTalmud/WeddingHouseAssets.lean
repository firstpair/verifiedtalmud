import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 9:3:3. The house acquired upon the son’s wedding is distinguished from its movables by Rabbi Hoshaia.
MODEL: Assume the whole qualifying house is identified and worth h. Movables worth m remain outside the acquisition. Do not extend this calculation to the later multi-room question.
-/
namespace Talmud.WeddingHouseAssets
open Catalog

def test (h m x y : Nat) := x=h ∧ x+y=h+m

theorem criterion (h m x y : Nat) (q : test h m x y) :
    y=m ∧ (x=h+m ↔ m=0) := by
  simp [test] at * <;> omega

theorem boundary (h m x y k : Nat) (q : test h m x y) :
    test h (m+k) x (y+k) ∧ (test h (m+k) (x+k) y ↔ k=0) := by
  simp [test] at * <;> omega

end Talmud.WeddingHouseAssets
