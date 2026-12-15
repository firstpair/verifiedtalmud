import VerifiedTalmud.Catalog
/-! 26b:20. The first flag says the eruv is for a priest, the second that it is placed in a field with a lost grave; that is permitted, as he can reach it in a closed box. The first flag says the eruv is for a priest, the second that it is placed among the graves; Rabbi Yehuda allows even that. -/
namespace Talmud.EruvOfAPriestAmongTheGraves
open Catalog

def words : List String := ["ולכהן", "בבית", "הפרס", "ר'", "יהודה", "אומר", "אפי'", "בין", "הקברות"]

abbrev eruvValid (p : Person) (priest betweenGraves : Bool) : Bool := !priest || !betweenGraves || decide (p = «rabbi-yehudah-b-ilai»)
abbrev perasAllowed (priest inPeras : Bool) : Bool := priest && inPeras

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["ולכהן", "בבית", "הפרס"]) ∧
    (perasAllowed a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 2 = ["בין", "הקברות"]) ∧
    (eruvValid «rabbi-yehudah-b-ilai» a b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.EruvOfAPriestAmongTheGraves
