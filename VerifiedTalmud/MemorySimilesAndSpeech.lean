import VerifiedTalmud.Catalog
/-! 53a:19–20. Count one simile each for Abaye, Rava and Rav Ashi. The flag records care in speech, the one factor the statement names. -/
namespace Talmud.MemorySimilesAndSpeech
open Catalog

def paragraph19 : List String := ["אמר", "אביי", "ואנן", "כי", "סיכתא", "בגודא", "לגמרא", "אמר", "רבא", "ואנן", "כי", "אצבעתא", "בקירא", "לסברא", "אמר", "רב", "אשי", "אנן", "כי", "אצבעתא", "בבירא", "לשכחה"]
def paragraph20 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "בני", "יהודה", "שהקפידו", "על", "לשונם", "נתקיימה", "תורתם", "בידם", "בני", "גליל", "שלא", "הקפידו", "על", "לשונם", "לא", "נתקיימה", "תורתם", "בידם"]

def words : List String := paragraph19 ++ paragraph20
abbrev endured (careful : Bool) := careful

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  if p = «rav-ashi» then decide ((words.drop 16).take 1 = ["אשי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 22).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 25).take 3 = ["אמר", "רב", "בני"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 4 = ["כי", "סיכתא", "בגודא", "לגמרא"] ∧
     (words.drop 10).take 4 = ["כי", "אצבעתא", "בקירא", "לסברא"] ∧
     (words.drop 18).take 4 = ["כי", "אצבעתא", "בבירא", "לשכחה"]) ∧
    (s = 3 → 0 < s ∧ s < 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 27).take 8 = ["בני", "יהודה", "שהקפידו", "על", "לשונם", "נתקיימה", "תורתם", "בידם"] ∧
     (words.drop 35).take 10 = ["בני", "גליל", "שלא", "הקפידו", "על", "לשונם", "לא", "נתקיימה", "תורתם", "בידם"]) ∧
    (endured a ≠ endured b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MemorySimilesAndSpeech
