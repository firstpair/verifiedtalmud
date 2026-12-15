import VerifiedTalmud.Catalog
/-! 70b:3. Fix all thirty-nine distinct labors in one lapse with ignorance of the labor prohibitions. Vary awareness of Shabbat and the proposed double-lapse rule. Contrast separate liabilities with one liability when Shabbat itself is also forgotten. -/
namespace Talmud.ThirtyNineInOneLapse
open Catalog

def words : List String := ["תנן", "אבות", "מלאכות", "ארבעים", "חסר", "אחת", "והוינן", "בה", "מנינא", "למה", "לי", "ואמר", "ר'", "יוחנן", "שאם", "עשאן", "כולן", "בהעלם", "אחד", "חייב", "על", "כל", "אחת", "ואחת", "אי", "אמרת", "בשלמא", "העלם", "זה", "וזה", "בידו", "חייב", "על", "כל", "אחת", "ואחת", "שפיר", "אלא", "אי", "אמרת", "העלם", "שבת", "בידו", "אינו", "חייב", "אלא", "אחת", "היכי", "משכחת", "לה", "בזדון", "שבת", "ושגגת", "מלאכות"]

abbrev count (awareDay separateDouble : Bool) : Nat := if awareDay || separateDouble then 40 - 1 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 3 = ["ואמר", "ר'", "יוחנן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 5 = ["אבות", "מלאכות", "ארבעים", "חסר", "אחת"] ∧
     (words.drop 14).take 10 = ["שאם", "עשאן", "כולן", "בהעלם", "אחד", "חייב", "על", "כל", "אחת", "ואחת"] ∧
     (words.drop 50).take 4 = ["בזדון", "שבת", "ושגגת", "מלאכות"]) ∧
    (count true d = 39) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 9 = ["העלם", "זה", "וזה", "בידו", "חייב", "על", "כל", "אחת", "ואחת"] ∧
     (words.drop 40).take 7 = ["העלם", "שבת", "בידו", "אינו", "חייב", "אלא", "אחת"]) ∧
    (count a true ≠ count a false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ThirtyNineInOneLapse
