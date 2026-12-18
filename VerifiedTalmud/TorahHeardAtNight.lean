import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 18b:16. The flag records words of Torah heard in the house at night. The model treats the saying as a rule and says nothing of other houses beyond the contrast. Apply the saying to each house. -/
namespace Talmud.TorahHeardAtNight
open Catalog

def words : List String := ["וא\"ר", "ירמיה", "בן", "אלעזר", "כל", "בית", "שנשמעין", "בו", "דברי", "תורה", "בלילה", "שוב", "אינו", "נחרב", "שנאמר", "(איוב", "לה,", "י)", "ולא", "אמר", "איה", "אלוה", "עושי", "נותן", "זמירות", "בלילה"]

abbrev destroyed (torahAtNight : Bool) := !torahAtNight

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jeremiah-b-eleazar» then decide ((words.drop 1).take 3 = ["ירמיה", "בן", "אלעזר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((words.drop 15).take 1 = ["(איוב"]) else
  false

theorem textualCase (t : Bool) :
    (participant «book-of-job» = true) ∧
    ((inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 4).take 10 = ["כל", "בית", "שנשמעין", "בו", "דברי", "תורה", "בלילה", "שוב", "אינו", "נחרב"]) ∧
    (destroyed t = false ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Bool) :
    (participant «book-of-job» = true) ∧
    ((inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 23).take 3 = ["נותן", "זמירות", "בלילה"]) ∧
    ((destroyed a || destroyed b) = false ↔ a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TorahHeardAtNight
