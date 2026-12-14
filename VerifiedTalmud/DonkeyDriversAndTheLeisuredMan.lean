import VerifiedTalmud.Catalog
/-! 62a:10. The first flag marks Abaye’s answer, the second that the mishna lists every profession. Without the answer, the list would serve only the case of a vow. The flags are as before. Abaye denies that the tanna listed the intervals only for the vow case. -/
namespace Talmud.DonkeyDriversAndTheLeisuredMan
open Catalog

def words : List String := ["החמרים", "אחת", "בשבת:", "אמר", "ליה", "רבה", "בר", "רב", "חנן", "לאביי", "איכפל", "תנא", "לאשמועינן", "טייל", "ופועל", "אמר", "ליה", "לא"]

abbrev onlyForVow (abayeAnswer listsAllProfessions : Bool) := !abayeAnswer && listsAllProfessions

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-chanan» then decide ((words.drop 5).take 4 = ["רבה", "בר", "רב", "חנן"]) else
  if p = «abaye» then decide ((words.drop 9).take 2 = ["לאביי", "איכפל"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 5 = ["איכפל", "תנא", "לאשמועינן", "טייל", "ופועל"]) ∧
    (onlyForVow false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 15).take 3 = ["אמר", "ליה", "לא"]) ∧
    (onlyForVow true l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DonkeyDriversAndTheLeisuredMan
