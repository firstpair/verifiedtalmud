import VerifiedTalmud.Catalog
/-! 32a:1–2. The cited tanna allows untying alone on both days. This is the cited position that leaves the latter clause challenged. -/
namespace Talmud.FasteningsOnLandAndOnVessels
open Catalog

def paragraph1 : List String := ["הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "חותמות", "שבקרקע", "מתיר", "אבל", "לא", "מפקיע", "ולא", "חותך", "אחד", "שבת", "ואחד", "יו\"ט", "ושבכלי", "בשבת", "מתיר", "אבל", "לא", "מפקיע", "ולא", "חותך", "ביום", "טוב", "מתיר", "ומפקיע", "וחותך"]
def paragraph2 : List String := ["תרצת", "לך", "רישא", "אלא", "סיפא", "קשיא"]

def words : List String := paragraph1 ++ paragraph2
inductive Method55 where | untie | unravel | cut deriving DecidableEq
open Method55
abbrev permits55 (vessel festival : Bool) (m : Method55) := m = untie ∨ (vessel = true ∧ festival = true)

theorem textualCase (f : Bool) (m : Method55) :
    ((words.drop 6).take 12 = ["חותמות", "שבקרקע", "מתיר", "אבל", "לא", "מפקיע", "ולא", "חותך", "אחד", "שבת", "ואחד", "יו\"ט"]) ∧
    (permits55 false f m ↔ m = untie) := by
  refine ⟨by decide, ?_⟩
  simp [permits55]

theorem consequence (m : Method55) :
    ((words.drop 18).take 13 = ["ושבכלי", "בשבת", "מתיר", "אבל", "לא", "מפקיע", "ולא", "חותך", "ביום", "טוב", "מתיר", "ומפקיע", "וחותך"] ∧
     (words.drop 31).take 6 = ["תרצת", "לך", "רישא", "אלא", "סיפא", "קשיא"]) ∧
    ((permits55 true true m ∧ ¬ permits55 true false m) ↔ m = unravel ∨ m = cut) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FasteningsOnLandAndOnVessels
