import VerifiedTalmud.Catalog
/-! 25a:20. Thigh of mother. Rabbi Meir. -/
namespace Talmud.FetusThighOfMother
open Catalog

def words : List String := ["אי", "אמרת", "בשלמא", "אם", "שיירו", "אינו", "משוייר", "עובר", "ירך", "אמו", "מש\"ה", "זכתה", "לו", "והוי", "ליה", "כמשחרר", "חצי", "עבדו", "ומני", "ר'", "מאיר", "היא", "כדתניא"]

abbrev acquires4974 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 19).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 3 = ["עובר", "ירך", "אמו"]) ∧
    (acquires4974 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 5 = ["ומני", "ר'", "מאיר", "היא", "כדתניא"]) ∧
    (acquires4974 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FetusThighOfMother
