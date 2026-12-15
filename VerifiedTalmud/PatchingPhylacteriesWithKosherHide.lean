import VerifiedTalmud.Catalog
/-! 48b:5. The first flag marks the hide of a kosher animal, the second that it was processed for their sake, the third the stricter view. On the first tanna’s view the hide of a kosher animal is fit even if it was not processed for their sake. The flags are as before. The dissent (Rabban Shimon ben Gamliel, written in abbreviation and not tagged) holds that even kosher hide is unfit until it is processed for their sake. -/
namespace Talmud.PatchingPhylacteriesWithKosherHide
open Catalog

def words : List String := ["תנאי", "היא", "דתניא", "ציפן", "זהב", "או", "שטלה", "עליהן", "עור", "של", "בהמה", "טמאה", "פסולות", "עור", "בהמה", "טהורה", "כשירות", "אע\"פ", "שלא", "עיבדן", "לשמן", "ר\"ש", "ב\"ג", "אומר", "אף", "עור", "בהמה", "טהורה", "פסולות", "עד", "שיעבדו", "לשמן"]

abbrev fit (kosherHide processedForTheirSake strict : Bool) : Bool := kosherHide && (processedForTheirSake || !strict)

theorem textualCase (p : Bool) :
    ((words.drop 13).take 4 = ["עור", "בהמה", "טהורה", "כשירות"]) ∧
    (fit true p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 24).take 8 = ["אף", "עור", "בהמה", "טהורה", "פסולות", "עד", "שיעבדו", "לשמן"]) ∧
    (fit true p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PatchingPhylacteriesWithKosherHide
