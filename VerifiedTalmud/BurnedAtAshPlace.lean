import VerifiedTalmud.Catalog
/-! 68b:1. North, outside camps. At the ash place. -/
namespace Talmud.BurnedAtAshPlace
open Catalog

def words : List String := ["לצפונה", "של", "ירושלים", "וחוץ", "לשלש", "מחנות", "ר'", "יוסי", "אומר", "אבית", "הדשן", "נשרפין"]

abbrev ashPlace4775 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 3 = ["ר'", "יוסי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 6 = ["לצפונה", "של", "ירושלים", "וחוץ", "לשלש", "מחנות"]) ∧
    (ashPlace4775 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 6 = ["ר'", "יוסי", "אומר", "אבית", "הדשן", "נשרפין"]) ∧
    (ashPlace4775 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurnedAtAshPlace
