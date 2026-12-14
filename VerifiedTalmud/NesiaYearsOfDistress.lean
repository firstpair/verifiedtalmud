import VerifiedTalmud.Catalog
/-! 14a:14. The paragraph gives only the title. The continuation of the story involves Rabbi Ami, which points to the later patriarch of this name. The catalog separates two patriarchs called Rabbi Yehuda Nesia. This model attaches the report to one of them and says nothing of the other. -/
namespace Talmud.NesiaYearsOfDistress
open Catalog

def words : List String := ["בשני", "דר'", "יהודה", "נשיאה", "הוה", "צערא"]

abbrev distressRecorded (p : Person) : Bool := decide (p = «rabbi-yehudah-nesia-(ii)»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-nesia-(ii)» then decide ((words.drop 2).take 2 = ["יהודה", "נשיאה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-nesia-(ii)» = true ∧
     (words.drop 0).take 6 = ["בשני", "דר'", "יהודה", "נשיאה", "הוה", "צערא"]) ∧
    (distressRecorded «rabbi-yehudah-nesia-(ii)» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-nesia-(ii)» = true ∧
     (words.drop 4).take 2 = ["הוה", "צערא"]) ∧
    (∀ p : Person, distressRecorded p = true → p = «rabbi-yehudah-nesia-(ii)») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.NesiaYearsOfDistress
