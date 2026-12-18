import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 108b:2. Shmuel’s formulation separates two quantity classes without specifying a numerical cutoff. In this two-class model exclusion exactly identifies the larger class. Within the two classes explicitly named in Shmuel’s statement, equal outcomes imply the preparations are in the same quantity class. -/
namespace Talmud.ShmuelBrineContrast
open Catalog

def words : List String := ["גמ׳", "מאי", "קאמר", "א\"ר", "יהודה", "אמר", "שמואל", "ה\"ק", "אין", "עושין", "מי", "מלח", "מרובין", "אבל", "עושה", "הוא", "מי", "מלח", "מועטין:"]

inductive Quantity where | little | much deriving DecidableEq
def allowed (q : Quantity) := q = .little

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 2 = ["אמר", "שמואל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 3 = ["יהודה", "אמר", "שמואל"]) else
  false

theorem textualCase (x : Quantity) :
    (participant «rav-yehudah-b-yechezkel» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 11 = ["אין", "עושין", "מי", "מלח", "מרובין", "אבל", "עושה", "הוא", "מי", "מלח", "מועטין:"]) ∧
    (¬ allowed x ↔ x = .much)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> unfold allowed <;> decide

theorem consequence (x y : Quantity) :
    (participant «rav-yehudah-b-yechezkel» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 11 = ["אין", "עושין", "מי", "מלח", "מרובין", "אבל", "עושה", "הוא", "מי", "מלח", "מועטין:"]) ∧
    ((allowed x ↔ allowed y) ↔ x = y)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> unfold allowed <;> decide

end Talmud.ShmuelBrineContrast
