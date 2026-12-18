import VerifiedTalmud.Catalog
import VerifiedTalmud.InheritanceSectionMerit
/-! 119b:1. The aligned continuation closes Rabbi Hideka’s citation of Rabbi Shimon HaShikmoni. Use the earlier model for direct introduction through Moses versus an occasion supplied by the daughters. Compare the daughters’ merit with the wood gatherer’s liability as the two occasions in 119a:7–8. Leave the wood gatherer unnamed. -/
namespace Talmud.MeritAndLiabilityAtTheFolioBoundary
open Catalog

def words : List String := ["שמגלגלים", "זכות", "על", "ידי", "זכאי", "וחובה", "על", "ידי", "חייב"]

abbrev earlier1616 := Talmud.InheritanceSectionMerit.throughMoses
abbrev matched1616 (positive meritorious : Bool) := positive == meritorious
def inPassage (p : Person) : Bool := [«rabbi-hidqa»,«rabbi-shimon-hashiqmoni»,«moses»].contains p

theorem textualCase (m : Bool) :
    (inPassage «rabbi-hidqa» = true ∧
     inPassage «rabbi-shimon-hashiqmoni» = true ∧
     inPassage «moses» = true ∧
     (words.drop 0).take 9 = ["שמגלגלים", "זכות", "על", "ידי", "זכאי", "וחובה", "על", "ידי", "חייב"]) ∧
    (matched1616 true m = true ↔ earlier1616 m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-hidqa» = true ∧
     inPassage «rabbi-shimon-hashiqmoni» = true ∧
     inPassage «moses» = true ∧
     (words.drop 1).take 8 = ["זכות", "על", "ידי", "זכאי", "וחובה", "על", "ידי", "חייב"]) ∧
    (matched1616 true m ≠ matched1616 false m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MeritAndLiabilityAtTheFolioBoundary
