import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11a:1. At 10b:16 Rabbi Yehuda HaNasi mourns Antoninus. Rav’s response to Adrakan’s death continues here. Encode Rav and Adrakan by true and the earlier pair by false. Restrict the model to these two occurrences. Matching the same deceased person forces the same speaker even though the wording is shared. -/
namespace Talmud.TheSecondBrokenBundle
open Catalog

def words : List String := ["נתפרדה", "חבילה"]

def context10bp16 : List String := ["אנטונינוס", "שמשיה", "לרבי", "אדרכן", "שמשיה", "לרב", "כי", "שכיב", "אנטונינוס", "א\"ר", "נתפרדה", "חבילה", "כי", "שכיב", "אדרכן", "אמר", "רב"]
abbrev lament2114 (rav adrakan : Bool) := rav = adrakan
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context10bp16.drop 16).take 1 = ["רב"]) else
  if p = «adrakan» then decide ((context10bp16.drop 14).take 1 = ["אדרכן"]) else
  if p = «antoninus1» then decide ((context10bp16.drop 8).take 1 = ["אנטונינוס"]) else
  if p = «rabi» then decide ((context10bp16.drop 2).take 1 = ["לרבי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «adrakan» = true ∧
     inPassage «antoninus1» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 2 = ["נתפרדה", "חבילה"]) ∧
    ((∃ a, lament2114 true a) ∧ (∃ b, lament2114 false b) ∧ ¬ (lament2114 true d ∧ lament2114 false d)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «adrakan» = true ∧
     inPassage «antoninus1» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 2 = ["נתפרדה", "חבילה"]) ∧
    ((∃ d, lament2114 r d ∧ lament2114 s d) ↔ r = s) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.TheSecondBrokenBundle
