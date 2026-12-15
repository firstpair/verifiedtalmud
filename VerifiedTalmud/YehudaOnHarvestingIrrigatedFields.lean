import VerifiedTalmud.Catalog
/-! 11a:3. One may harvest irrigated fields and fields in valleys, but may not stack the grain. The first flag is harvesting; the second stacking; the third that the ruling follows Rabbi Yehuda. It was established as following Rabbi Yehuda, which raises the difficulty. The first flag is harvesting; the second stacking; the third that the ruling follows Rabbi Yehuda. -/
namespace Talmud.YehudaOnHarvestingIrrigatedFields
open Catalog

def words : List String := ["אלא", "הא", "דתנן", "קוצרין", "בית", "השלחים", "ושבעמקים", "אבל", "לא", "גודשין", "ואוקימנא", "כרבי", "יהודה", "מאי", "איכא", "למימר"]

abbrev mayStack (harvest stack yehuda : Bool) : Bool := harvest && !(stack && yehuda)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 7 = ["קוצרין", "בית", "השלחים", "ושבעמקים", "אבל", "לא", "גודשין"]) ∧
    (mayStack true false y = true ∧ mayStack true true true = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (s y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 6 = ["ואוקימנא", "כרבי", "יהודה", "מאי", "איכא", "למימר"]) ∧
    (mayStack false s y = false ∧ mayStack true true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases y <;> decide

end Talmud.YehudaOnHarvestingIrrigatedFields
