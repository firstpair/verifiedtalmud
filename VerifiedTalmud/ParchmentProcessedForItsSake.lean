import VerifiedTalmud.Catalog
/-! 45b:8–9. Covered with the skin of a kosher animal they are valid, even if it was not processed for their sake. The flags are a kosher skin, processing for their sake, and Rabban Shimon ben Gamliel's view. Even with the skin of a kosher animal they are invalid until it is processed for their sake. He is taken to be the Tanna Rabban Shimon ben Gamliel II. -/
namespace Talmud.ParchmentProcessedForItsSake
open Catalog

def paragraph8 : List String := ["ורשב\"ג", "עיבוד", "לשמן", "בעי", "כתיבה", "לשמן", "לא", "בעי"]
def paragraph9 : List String := ["דתניא", "ציפן", "זהב", "או", "שטלה", "עליהן", "עור", "בהמה", "טמאה", "פסולות", "עור", "בהמה", "טהורה", "כשרות", "ואע\"פ", "שלא", "עיבדן", "לשמן", "רבי", "שמעון", "בן", "גמליאל", "אומר", "אפילו", "עור", "בהמה", "טהורה", "פסולות", "עד", "שיעבדן", "לשמן"]

def words : List String := paragraph8 ++ paragraph9
abbrev valid (pureSkin processedForSake rsg : Bool) : Bool := pureSkin && (processedForSake || !rsg)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 26).take 4 = ["רבי", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 18).take 4 = ["עור", "בהמה", "טהורה", "כשרות"]) ∧
    (valid true p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 36).take 3 = ["עד", "שיעבדן", "לשמן"]) ∧
    (valid true false true = false ∧ valid s true true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ParchmentProcessedForItsSake
