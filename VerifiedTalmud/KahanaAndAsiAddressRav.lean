import VerifiedTalmud.Catalog
/-! 6b:17. Rav Kahana and Rav Asi spoke to Rav, their teacher. Rav Asi, Rav’s colleague and student, is rav-assi (I). Plain Rav Kahana is left unnamed by convention. Two students spoke together: Rav Kahana and Rav Asi. The first flag is that two students spoke; the second that they addressed their teacher. -/
namespace Talmud.KahanaAndAsiAddressRav
open Catalog

def words : List String := ["אמרי", "ליה", "רב", "כהנא", "ורב", "אסי", "לרב"]

abbrev addressee : Person := «rav»
abbrev speakerAsi : Person := «rav-assi»
abbrev objection (twoStudents toTeacher : Bool) : Bool := twoStudents && toTeacher

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 1 = ["לרב"]) else
  if p = «rav-assi» then decide ((words.drop 4).take 2 = ["ורב", "אסי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 4).take 3 = ["ורב", "אסי", "לרב"]) ∧
    (addressee = «rav» ∧ objection true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 0).take 4 = ["אמרי", "ליה", "רב", "כהנא"]) ∧
    (objection true true = true ∧ objection s false = false ∧ speakerAsi = «rav-assi») := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.KahanaAndAsiAddressRav
