import VerifiedTalmud.Catalog
/-! 43b:15. The day flag marks Yom Kippur. Under the opening view the flask is specific to that day. Yehuda always uses the flask for the High Priest. The two views therefore differ only on ordinary days. -/
namespace Talmud.TheHighPriestsGoldenFlask
open Catalog

def words : List String := ["בכל", "יום", "כהן", "גדול", "מקדש", "ידיו", "ורגליו", "מן", "הכיור", "והיום", "מן", "הקיתון", "של", "זהב", "ר'", "יהודה", "אומר", "לעולם", "כ\"ג", "מקדש", "ידיו", "ורגליו", "מן", "הקיתון", "של", "זהב"]

abbrev flask (yehudah specialDay : Bool) := yehudah || specialDay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 14 = ["בכל", "יום", "כהן", "גדול", "מקדש", "ידיו", "ורגליו", "מן", "הכיור", "והיום", "מן", "הקיתון", "של", "זהב"]) ∧
    (flask false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 9 = ["לעולם", "כ\"ג", "מקדש", "ידיו", "ורגליו", "מן", "הקיתון", "של", "זהב"]) ∧
    ((flask true d ≠ flask false d) ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheHighPriestsGoldenFlask
