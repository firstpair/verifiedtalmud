import VerifiedTalmud.Catalog
/-! 85a:15. Use the latter Rabbis’ rule for this case. Compare liability alone, independently of amounts. The school of Rabbi Yishmael reads the doubled verb as permission independent of the compensation test. -/
namespace Talmud.HealingAndLostTimeLiability
open Catalog

def words : List String := ["ולרבנן", "בתראי", "דאמרי", "כל", "שחייב", "בשבת", "חייב", "בריפוי", "וכל", "שאינו", "חייב", "בשבת", "אינו", "חייב", "בריפוי", "ריפוי", "דתנא", "ביה", "קרא", "למה", "לי", "מיבעי", "ליה", "לכדתנא", "דבי", "ר'", "ישמעאל", "דתניא", "דבי", "ר'", "ישמעאל", "אומר", "(שמות", "כא,", "יט)", "ורפא", "ירפא", "מכאן", "שניתן", "רשות", "לרופא", "לרפאות"]

abbrev parallelCosts (time care : Bool) := (time = true → care = true) ∧ (time = false → care = false)
abbrev reading (time care permission : Bool) := parallelCosts time care ∧ permission = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 24).take 3 = ["דבי", "ר'", "ישמעאל"]) else
  false

theorem textualCase (t c : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 12 = ["כל", "שחייב", "בשבת", "חייב", "בריפוי", "וכל", "שאינו", "חייב", "בשבת", "אינו", "חייב", "בריפוי"]) ∧
    (parallelCosts t c ↔ t = c) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

theorem consequence (t p : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 35).take 7 = ["ורפא", "ירפא", "מכאן", "שניתן", "רשות", "לרופא", "לרפאות"]) ∧
    (reading t t p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.HealingAndLostTimeLiability
