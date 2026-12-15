import VerifiedTalmud.Catalog
/-! 9b:12–13. Sightings are counted from the first. The first and second suffice from their time; at the third she is like all women and impure for the preceding day. After three periods with no sighting, a new count starts; at the third sighting of the new series she is again like all women. -/
namespace Talmud.GirlBeforeHerTimeThirdSighting
open Catalog

def paragraph12 : List String := ["ת\"ר", "תנוקת", "שלא", "הגיע", "זמנה", "לראות", "וראתה", "פעם", "ראשונה", "דיה", "שעתה", "שניה", "דיה", "שעתה", "שלישית", "הרי", "היא", "ככל", "הנשים", "ומטמאה", "מעת", "לעת", "ומפקידה", "לפקידה"]
def paragraph13 : List String := ["עברו", "עליה", "שלש", "עונות", "וראתה", "דיה", "שעתה", "ועוד", "עברו", "עליה", "שלש", "עונות", "וראתה", "דיה", "שעתה", "ועוד", "עברו", "עליה", "שלש", "עונות", "וראתה", "הרי", "היא", "ככל", "הנשים", "ומטמאה", "מעת", "לעת", "ומפקידה", "לפקידה"]

def words : List String := paragraph12 ++ paragraph13
abbrev retroactive (sightings : Nat) : Bool := 3 ≤ sightings

theorem textualCase  :
    ((words.drop 14).take 5 = ["שלישית", "הרי", "היא", "ככל", "הנשים"]) ∧
    (retroactive 1 = false ∧ retroactive 2 = false ∧ retroactive 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 24).take 7 = ["עברו", "עליה", "שלש", "עונות", "וראתה", "דיה", "שעתה"]) ∧
    (retroactive (n + 3) = true) := by
  refine ⟨by decide, ?_⟩
  simp [retroactive]

end Talmud.GirlBeforeHerTimeThirdSighting
