import VerifiedTalmud.Catalog
/-! 14a:9–10. Start with sowing land. The second flag denotes a field included by the general term in the argument. Treat vineyards, reed beds and tree plantations as fields. Vary whether two also count as sowing land. -/
namespace Talmud.AgriculturalFieldExtension
open Catalog

def paragraph9 : List String := ["איתיביה", "בית", "זרע", "אין", "לי", "אלא", "בית", "זרע", "שדה", "גפנים", "ושדה", "קנים", "ושדה", "אילנות", "מנין"]
def paragraph10 : List String := ["ת\"ל", "שדה", "מ\"מ", "אמר", "ליה", "ה\"נ", "פודה", "וחוזר", "ופודה"]

def words : List String := paragraph9 ++ paragraph10
abbrev scope (seed generalField : Bool) := seed || generalField

theorem textualCase (a b : Bool) :
    ((words.drop 1).take 7 = ["בית", "זרע", "אין", "לי", "אלא", "בית", "זרע"] ∧
     (words.drop 15).take 3 = ["ת\"ל", "שדה", "מ\"מ"]) ∧
    (scope a b ≠ a ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 8).take 7 = ["שדה", "גפנים", "ושדה", "קנים", "ושדה", "אילנות", "מנין"]) ∧
    (scope a true = scope b true ∧ scope a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AgriculturalFieldExtension
