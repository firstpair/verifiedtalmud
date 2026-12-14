import VerifiedTalmud.Catalog
/-! 74b:8–9. They differ over the offspring of a man and his sister, as against the offspring of a married woman, whom both call a mamzer. The flags are: from a married woman, from a sister, and Rabbi Yehuda’s view. For Rabbi Yehuda the offspring of a married woman is a mamzer but the offspring of a sister is not; the first tanna counts both. -/
namespace Talmud.MamzerFromHisSister
open Catalog

def paragraph8 : List String := ["אלא", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "הכא", "ממזר", "מאחותו", "וממזר", "מאשת", "איש", "איכא", "בינייהו"]
def paragraph9 : List String := ["ת\"ק", "סבר", "אפי'", "ממזר", "מאחותו", "נמי", "הוי", "ממזר", "ור'", "יהודה", "סבר", "מאשת", "איש", "הוי", "ממזר", "מאחותו", "לא", "הוי", "ממזר"]

def words : List String := paragraph8 ++ paragraph9
abbrev mamzer (fromMarried fromSister yehudaView : Bool) := fromMarried || (fromSister && !yehudaView)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 4).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 3 = ["ור'", "יהודה", "סבר"]) else
  false

theorem textualCase (s y : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 8 = ["הכא", "ממזר", "מאחותו", "וממזר", "מאשת", "איש", "איכא", "בינייהו"]) ∧
    (mamzer true s y = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases y <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 11 = ["ור'", "יהודה", "סבר", "מאשת", "איש", "הוי", "ממזר", "מאחותו", "לא", "הוי", "ממזר"]) ∧
    (mamzer false true true = false ∧ mamzer false s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MamzerFromHisSister
