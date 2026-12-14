import VerifiedTalmud.Catalog
/-! 44b:1. First flag: the blood permits the oil for the thumbs; second: the view of Rabbi Meir. Rabbi Meir holds one is liable, since the blood permits it. When the log comes by itself, the leper’s blood has already been offered and does not permit it, so it is not piggul even for Rabbi Meir. -/
namespace Talmud.LeperLogOfOilAndPiggul
open Catalog

def words : List String := ["הרי", "לוג", "[הבא]", "בפני", "עצמו", "דלכ\"ע", "מתנותיו", "שרו", "ליה", "ולא", "מפגלין", "ליה", "דתניא", "לוג", "שמן", "של", "מצורע", "חייבין", "עליו", "משום", "פיגול", "מפני", "שדם", "מתירו", "לבהונות", "דברי", "ר\"מ"]

abbrev piggulLiable (bloodPermits meir : Bool) : Bool := bloodPermits && meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 26).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 8 = ["חייבין", "עליו", "משום", "פיגול", "מפני", "שדם", "מתירו", "לבהונות"]) ∧
    (piggulLiable true true = true ∧ piggulLiable false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 2 = ["בפני", "עצמו"]) ∧
    (piggulLiable false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.LeperLogOfOilAndPiggul
