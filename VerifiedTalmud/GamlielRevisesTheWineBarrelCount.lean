import VerifiedTalmud.Catalog
/-! 6b:9. Model the initial answer by all barrels and the revised answer by only the last barrel, if any. The count changes exactly when there is more than one. For a nonempty sequence the number removed from the initial count is exactly the number preceding the last barrel. -/
namespace Talmud.GamlielRevisesTheWineBarrelCount
open Catalog

def words : List String := ["ת\"ש", "שוב", "מעשה", "בשפחה", "של", "רבן", "גמליאל", "שהיתה", "גפה", "חביות", "של", "יין", "ובין", "כל", "אחת", "ואחת", "מדיחה", "ידיה", "במים", "ובודקת", "ובאחרונה", "בדקה", "ומצאה", "טמאה", "ובאת", "ושאלה", "לרבן", "גמליאל", "ואמר", "לה", "כולן", "טמאות", "אמרה", "לו", "והלא", "בדיקה", "היתה", "לי", "בין", "כל", "אחת", "ואחת", "אמר", "לה", "אם", "כן", "היא", "טמאה", "וכולן", "טהורות"]

def affected (n : Nat) (checks : Bool) := if checks then min n 1 else n

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 5).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 30).take 2 = ["כולן", "טמאות"] ∧
     (words.drop 38).take 4 = ["בין", "כל", "אחת", "ואחת"] ∧
     (words.drop 46).take 4 = ["היא", "טמאה", "וכולן", "טהורות"]) ∧
    (affected n true ≠ affected n false ↔ 1 < n) := by
  refine ⟨by decide, ?_⟩
  simp only [affected, ite_true, Bool.false_eq_true, ite_false]
  omega

theorem consequence (n : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 20).take 2 = ["ובאחרונה", "בדקה"] ∧
     (words.drop 44).take 6 = ["אם", "כן", "היא", "טמאה", "וכולן", "טהורות"]) ∧
    (0 < n → affected n false - affected n true + 1 = n) := by
  refine ⟨by decide, ?_⟩
  simp only [affected, ite_true, Bool.false_eq_true, ite_false]
  omega

end Talmud.GamlielRevisesTheWineBarrelCount
