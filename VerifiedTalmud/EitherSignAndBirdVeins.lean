import VerifiedTalmud.Catalog
/-! 28b:2–3. The flags record cutting the windpipe and the gullet. The Gemara infers this from Rava’s praise of his son Yosef. A true flag denotes a bird and a false flag a domesticated animal. -/
namespace Talmud.EitherSignAndBirdVeins
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "רב", "יוסף", "בריה", "נבדקיה", "לקנה", "ונשחטיה", "לקנה", "ולכשריה", "והדר", "לפכוה", "לושט", "ולבדקיה", "אמר", "רבא", "חכים", "יוסף", "ברי", "בטרפות", "כר'", "יוחנן", "אלמא", "אחד", "דקאמר", "או", "האי", "או", "האי:"]
def paragraph3 : List String := ["ר'", "יהודה", "אומר", "עד", "שישחוט:", "אמר", "רב", "חסדא", "לא", "א\"ר", "יהודה", "אלא", "בעוף", "הואיל", "וצולהו", "כולו", "כאחד", "אבל", "בהמה", "כיון", "דמנתחה", "אבר", "אבר", "לא", "צריך"]

def words : List String := paragraph2 ++ paragraph3
abbrev valid (windpipe gullet : Bool) := windpipe || gullet
abbrev mustCutVeins (bird : Bool) := bird

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-rava» then decide ((words.drop 17).take 2 = ["יוסף", "ברי"]) else
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 1 = ["יוחנן"]) else
  if p = «rav-chisda» then decide ((words.drop 36).take 1 = ["חסדא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["יהודה", "אומר"]) else
  false

theorem textualCase (w g : Bool) :
    (inPassage «rav-yosef-b-rava» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 6 = ["אחד", "דקאמר", "או", "האי", "או", "האי:"]) ∧
    (valid w g = true ↔ w = true ∨ g = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases g <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yosef-b-rava» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 6 = ["אלא", "בעוף", "הואיל", "וצולהו", "כולו", "כאחד"] ∧
     (words.drop 46).take 8 = ["אבל", "בהמה", "כיון", "דמנתחה", "אבר", "אבר", "לא", "צריך"]) ∧
    (mustCutVeins b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.EitherSignAndBirdVeins
