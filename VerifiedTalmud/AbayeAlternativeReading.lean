import VerifiedTalmud.Catalog
/-! 70a:1–4. Compare the single association with a reading that also covers concurrent reports. The flags record reports, not actual paternity. Count the two reports as independent flags. An example with neither cannot by itself decide the case with both. -/
namespace Talmud.AbayeAlternativeReading
open Catalog

def paragraph1 : List String := ["אבל", "דיימא", "מניה", "אע\"ג", "דדיימא", "מעלמא", "בתריה", "דידיה", "שדינן", "ליה"]
def paragraph2 : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דקתני", "ילדה", "תאכל", "היכי", "דמי", "אילימא", "דדיימא", "מניה", "ולא", "דיימא", "מעלמא", "צריכא", "למימר", "דתיכול", "אלא", "לאו", "דדיימא", "נמי", "מעלמא"]
def paragraph3 : List String := ["ומה", "התם", "דלהאי", "איסורא", "ולהאי", "איסורא", "בתריה", "דידיה", "שדינן", "ליה", "הכא", "דלהאי", "איסורא", "ולהאי", "היתירא", "לא", "כל", "שכן"]
def paragraph4 : List String := ["א\"ל", "אביי", "לעולם", "אימא", "לך", "כל", "היכא", "דדיימא", "מעלמא", "אע\"ג", "דדיימא", "מניה", "אמר", "רב", "הולד", "ממזר", "ומתני'", "בדלא", "דיימא", "כלל:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev contested (him others : Bool) := him = true ∧ others = true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 53).take 1 = ["אביי"]) else
  false

theorem textualCase (him others : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 3 = ["אע\"ג", "דדיימא", "מעלמא"] ∧
     (words.drop 29).take 5 = ["אלא", "לאו", "דדיימא", "נמי", "מעלמא"]) ∧
    ((him = true ∧ ¬ (him = true ∧ others = false)) ↔ contested him others) := by
  refine ⟨by decide, ?_⟩
  cases him <;> cases others <;> decide

theorem consequence (him others : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 53).take 4 = ["אביי", "לעולם", "אימא", "לך"] ∧
     (words.drop 69).take 3 = ["בדלא", "דיימא", "כלל:"]) ∧
    ((him = false ∧ others = false) → ¬ contested him others) := by
  refine ⟨by decide, ?_⟩
  cases him <;> cases others <;> decide

end Talmud.AbayeAlternativeReading
