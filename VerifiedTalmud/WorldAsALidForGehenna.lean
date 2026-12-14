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

theorem textualCase  :
    ((words.drop 1).take 9 = ["מצרים", "הי'", "ארבע", "מאות", "פרסה", "על", "ארבע", "מאות", "פרסה"]) ∧
    (egypt = 160000 ∧ world = 3600 * egypt) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 7 = ["נמצא", "כל", "העולם", "כולו", "ככיסוי", "קדירה", "לגיהנם"]) ∧
    (gehenna = 60 ^ 3 * world ∧ world < gehenna) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorldAsALidForGehenna
