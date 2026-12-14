import VerifiedTalmud.Catalog
/-! 109b:18. Code 1 stands for binding the speaker before a lion, code 2 for throwing boiling water at him, code 0 for no answer. Now in office, he would throw a kettle of boiling water at whoever tells him to step down; no one asking, nothing happens. -/
namespace Talmud.KettleForTheOfficeOfNasi
open Catalog

def words : List String := ["תניא", "אמר", "ר'", "יהושע", "בן", "פרחיה", "בתחלה", "כל", "האומר", "עלה", "לה", "אני", "כופתו", "ונותנו", "לפני", "הארי", "עתה", "כל", "האומר", "לי", "לירד", "ממנה", "אני", "מטיל", "עליו", "קומקום", "של", "חמין"]

abbrev reaction (inOffice asked : Bool) : Nat := if !asked then 0 else if inOffice then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «yehoshua-b-perachya» then decide ((words.drop 3).take 3 = ["יהושע", "בן", "פרחיה"]) else
  false

theorem textualCase  :
    (inPassage «yehoshua-b-perachya» = true ∧
     (words.drop 6).take 5 = ["בתחלה", "כל", "האומר", "עלה", "לה"]) ∧
    (reaction false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «yehoshua-b-perachya» = true ∧
     (words.drop 16).take 6 = ["עתה", "כל", "האומר", "לי", "לירד", "ממנה"]) ∧
    (reaction true true = 2 ∧ reaction o false = 0) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.KettleForTheOfficeOfNasi
