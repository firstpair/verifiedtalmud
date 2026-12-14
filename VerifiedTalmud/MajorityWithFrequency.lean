import VerifiedTalmud.Catalog
/-! 24a:2–3. The majority is assumed throughout. The first flag marks a source that is also frequent, the second a nearer source. Blood there is impure, as from the uterus, though the upper chamber is nearer. There the majority is also frequent, and then no one follows proximity; the disputed case of majority without frequency is left open. -/
namespace Talmud.MajorityWithFrequency
open Catalog

def paragraph2 : List String := ["אמר", "אביי", "אף", "אנן", "נמי", "תנינא", "דם", "שנמצא", "בפרוזדור", "ספיקו", "טמא", "שחזקתו", "מן", "המקור", "ואע\"ג", "דאיכא", "עלייה", "דמקרבא"]
def paragraph3 : List String := ["א\"ל", "רבא", "רוב", "ומצוי", "קא", "אמרת", "רוב", "ומצוי", "ליכא", "למאן", "דאמר"]

def words : List String := paragraph2 ++ paragraph3
abbrev majorityWins (frequent proximity : Bool) := frequent || !proximity

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "אף"]) else
  if p = «rava» then decide ((words.drop 18).take 3 = ["א\"ל", "רבא", "רוב"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["ספיקו", "טמא", "שחזקתו", "מן", "המקור"]) ∧
    (majorityWins true true = true ∧ majorityWins f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 5 = ["רוב", "ומצוי", "ליכא", "למאן", "דאמר"]) ∧
    (majorityWins true p = true ∧ majorityWins false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MajorityWithFrequency
