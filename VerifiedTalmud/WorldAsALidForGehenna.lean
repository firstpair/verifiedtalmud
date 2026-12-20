import VerifiedTalmud.Catalog
/-! 94a:9. Egypt is four hundred by four hundred parasangs. Each named region is one sixtieth of the next, so the world is 3,600 times the area of Egypt. Through the garden and Eden the ratio from the world to Gehenna is sixty cubed. -/
namespace Talmud.WorldAsALidForGehenna
open Catalog

def words : List String := ["ת\"ש", "מצרים", "הי'", "ארבע", "מאות", "פרסה", "על", "ארבע", "מאות", "פרסה", "ומצרים", "אחד", "מששים", "בכוש", "וכוש", "אחד", "מששים", "בעולם", "ועולם", "אחד", "מששים", "בגן", "וגן", "אחד", "מששים", "בעדן", "ועדן", "אחד", "מששים", "בגיהנם", "נמצא", "כל", "העולם", "כולו", "ככיסוי", "קדירה", "לגיהנם", "תיובתא"]

abbrev egypt : Nat := 400 * 400
abbrev cush : Nat := 60 * egypt
abbrev world : Nat := 60 * cush
abbrev garden : Nat := 60 * world
abbrev eden : Nat := 60 * garden
abbrev gehenna : Nat := 60 * eden

theorem scale2 (n : Nat) : 60 * (60 * n) = 3600 * n :=
  (Nat.mul_assoc 60 60 n).symm

theorem scale3 (n : Nat) : 60 * (60 * (60 * n)) = 60 ^ 3 * n := by
  rw [← Nat.mul_assoc 60 60, ← Nat.mul_assoc 3600 60]

theorem larger (n : Nat) (h : 0 < n) : n < 60 * n :=
  calc
    n = 1 * n := (Nat.one_mul n).symm
    _ < 60 * n := Nat.mul_lt_mul_of_pos_right (by decide) h

theorem textualCase  :
    ((words.drop 1).take 9 = ["מצרים", "הי'", "ארבע", "מאות", "פרסה", "על", "ארבע", "מאות", "פרסה"]) ∧
    (egypt = 160000 ∧ world = 3600 * egypt) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, scale2 egypt⟩

theorem consequence  :
    ((words.drop 30).take 7 = ["נמצא", "כל", "העולם", "כולו", "ככיסוי", "קדירה", "לגיהנם"]) ∧
    (gehenna = 60 ^ 3 * world ∧ world < gehenna) := by
  refine ⟨by decide, ?_⟩
  have pos : 0 < world := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (by decide)))
  have g := Nat.mul_pos (show 0 < 60 by decide) pos
  have e := Nat.mul_pos (show 0 < 60 by decide) g
  exact ⟨scale3 world, Nat.lt_trans (larger world pos) (Nat.lt_trans (larger garden g) (larger eden e))⟩

end Talmud.WorldAsALidForGehenna
