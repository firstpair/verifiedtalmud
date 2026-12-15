import VerifiedTalmud.Catalog
/-! 16b:1. The first flag marks an animal broken for labor, the second a large animal. Rabbi Yehuda permits selling a damaged large animal but not a sound one. Rabbi Yehuda of the mishna is Rabbi Yehuda bar Ilai. The flags are as above. Rav Ashi says an unspecified lion is “broken” for labor, so it counts as damaged. -/
namespace Talmud.AnUnspecifiedLionIsBrokenForLabor
open Catalog

def words : List String := ["ואליבא", "דרבי", "יהודה", "רב", "אשי", "אמר", "סתם", "ארי", "שבור", "הוא", "אצל", "מלאכה"]

abbrev maySell (damaged largeBeast : Bool) : Bool := damaged || !largeBeast

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 3 = ["דרבי", "יהודה", "רב"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["ואליבא", "דרבי", "יהודה"]) ∧
    (maySell true l = true ∧ maySell false true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["סתם", "ארי", "שבור", "הוא", "אצל", "מלאכה"]) ∧
    (maySell true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.AnUnspecifiedLionIsBrokenForLabor
