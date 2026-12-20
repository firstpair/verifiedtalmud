import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 70a:7. Use two financial states, one at the birds and one at the guilt offering. Evaluate only Yehuda and Eliezer ben Yaakov. A true value marks the higher category. Compare an earlier state with its opposite at the later rite. Yehuda follows the later state and Eliezer ben Yaakov retains the earlier one. -/
namespace Talmud.TheBirdsAndTheGuiltOffering
open Catalog

def words : List String := ["ורבי", "יהודה", "אומר", "הכל", "הולך", "אחר", "אשם", "רבי", "אליעזר", "בן", "יעקב", "אומר", "הכל", "הולך", "אחר", "צפורים"]


def usesBirds (p : Person) := decide (p = «eliezer-ben-yaakov-niddah»)
def assessment (p : Person) (early late : Bool) := if usesBirds p then early else late

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ורבי", "יהודה"]) else
  if p = «eliezer-ben-yaakov-niddah» then decide ((words.drop 7).take 4 = ["רבי", "אליעזר", "בן", "יעקב"]) else
  false

theorem whichSnapshot (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «eliezer-ben-yaakov-niddah» = true ∧
     (words.drop 0).take 16 = ["ורבי", "יהודה", "אומר", "הכל", "הולך", "אחר", "אשם", "רבי", "אליעזר", "בן", "יעקב", "אומר", "הכל", "הולך", "אחר", "צפורים"]) ∧
    (assessment «rabbi-yehudah-b-ilai» a b ≠ assessment «eliezer-ben-yaakov-niddah» a b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem singleTransition (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «eliezer-ben-yaakov-niddah» = true ∧
     (words.drop 3).take 4 = ["הכל", "הולך", "אחר", "אשם"] ∧
     (words.drop 12).take 4 = ["הכל", "הולך", "אחר", "צפורים"]) ∧
    (assessment «rabbi-yehudah-b-ilai» a (!a) = (!a) ∧ assessment «eliezer-ben-yaakov-niddah» a (!a) = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheBirdsAndTheGuiltOffering
