import VerifiedTalmud.Catalog
/-! 7a:2. Given the final verdict and flight, that court retains its ruling independently of the separate testimony described next. Assume the person is identified and the final verdict is reported. The model tracks two witnesses identifying the court and the original witnesses. -/
namespace Talmud.TheFugitiveAndThePriorVerdict
open Catalog

def words : List String := ["מתני׳", "מי", "שנגמר", "דינו", "וברח", "ובא", "לפני", "אותו", "ב\"ד", "אין", "סותרין", "את", "דינו", "כל", "מקום", "שיעמדו", "שנים", "ויאמרו", "מעידים", "אנו", "באיש", "פלוני", "שנגמר", "דינו", "בב\"ד", "של", "פלוני", "ופלוני", "ופלוני", "עדיו", "הרי", "זה", "יהרג"]

abbrev record434 (same two court witnesses : Bool) := same || (two && court && witnesses)

theorem textualCase (t c w : Bool) :
    ((words.drop 1).take 12 = ["מי", "שנגמר", "דינו", "וברח", "ובא", "לפני", "אותו", "ב\"ד", "אין", "סותרין", "את", "דינו"]) ∧
    (record434 true t c w = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> cases w <;> decide

theorem consequence (t c w : Bool) :
    ((words.drop 13).take 5 = ["כל", "מקום", "שיעמדו", "שנים", "ויאמרו"] ∧
     (words.drop 22).take 8 = ["שנגמר", "דינו", "בב\"ד", "של", "פלוני", "ופלוני", "ופלוני", "עדיו"]) ∧
    (record434 false t c w = true ↔ t = true ∧ c = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> cases w <;> decide

end Talmud.TheFugitiveAndThePriorVerdict
