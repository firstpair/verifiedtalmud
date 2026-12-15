import VerifiedTalmud.Catalog
/-! 21a:8. Retain the conjunctions and verify that joining the ten entries reproduces the entire sequence between the introduction and the ruling. Follow the aligned explanation that these finds lack distinguishing marks. Make no ruling on cases outside the list. -/
namespace Talmud.TenKindsOfUnmarkedFinds
open Catalog

def words : List String := ["אלו", "מציאות", "שלו", "מצא", "פירות", "מפוזרין", "מעות", "מפוזרות", "כריכות", "ברשות", "הרבים", "ועגולי", "דבילה", "ככרות", "של", "נחתום", "מחרוזות", "של", "דגים", "וחתיכות", "של", "בשר", "וגיזי", "צמר", "הלקוחין", "ממדינתן", "ואניצי", "פשתן", "ולשונות", "של", "ארגמן", "הרי", "אלו", "שלו", "דברי", "רבי", "מאיר"]

abbrev finds := [["פירות", "מפוזרין"], ["מעות", "מפוזרות"], ["כריכות", "ברשות", "הרבים"], ["ועגולי", "דבילה"], ["ככרות", "של", "נחתום"], ["מחרוזות", "של", "דגים"], ["וחתיכות", "של", "בשר"], ["וגיזי", "צמר", "הלקוחין", "ממדינתן"], ["ואניצי", "פשתן"], ["ולשונות", "של", "ארגמן"]]
abbrev covered (item : List String) (marked : Bool) := item ∈ finds ∧ marked = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 35).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 8 = ["מצא", "פירות", "מפוזרין", "מעות", "מפוזרות", "כריכות", "ברשות", "הרבים"] ∧
     (words.drop 28).take 3 = ["ולשונות", "של", "ארגמן"]) ∧
    (finds.length = 10 ∧ finds.Nodup ∧ finds.flatten = (words.take 31).drop 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (item : List String) (marked : Bool) (h : item ∈ finds) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 31).take 6 = ["הרי", "אלו", "שלו", "דברי", "רבי", "מאיר"]) ∧
    (covered item marked ↔ marked = false) := by
  refine ⟨by decide, ?_⟩
  simp [covered, h]

end Talmud.TenKindsOfUnmarkedFinds
