import VerifiedTalmud.Catalog
/-! 73b:15. The flags mark the act and that she may be saved at the cost of his life. When she yields so that he not kill her, his life is not at stake and the fine applies. Rabbi Yehuda (bar Ilai), who allows saving her only when she does not yield; the model names him. -/
namespace Talmud.RavaOnTheSisterWhoYields
open Catalog

def words : List String := ["רבא", "אמר", "במניחתו", "שלא", "יהרגנה", "ור'", "יהודה", "היא"]

abbrev fineDue (violatedSister mayBeKilled : Bool) : Bool := violatedSister && !mayBeKilled
abbrev followed : Person := «rabbi-yehudah-b-ilai»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 3 = ["במניחתו", "שלא", "יהרגנה"]) ∧
    (fineDue true k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 3 = ["ור'", "יהודה", "היא"]) ∧
    (followed = «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaOnTheSisterWhoYields
