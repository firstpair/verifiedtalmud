import VerifiedTalmud.Catalog
/-! 30a:2. A true flag marks a scroll of a single book of the Torah and a false flag a complete Torah scroll. The baraita contrasts the Torah scroll with the single books. The passage goes on to challenge this answer. -/
namespace Talmud.EndingMidColumn
open Catalog

def words : List String := ["אידך", "דאמר", "רב", "הכותב", "ס\"ת", "ובא", "לגמור", "גומר", "ואפילו", "באמצע", "הדף", "מיתיבי", "הכותב", "ס\"ת", "בא", "לו", "לגמור", "לא", "יגמור", "באמצע", "הדף", "כדרך", "שגומר", "בחומשין", "אלא", "מקצר", "והולך", "עד", "סוף", "הדף", "כי", "קא", "אמר", "רב", "בחומשין"]

abbrev mayEndMidColumn (chumash : Bool) := chumash

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["דאמר", "רב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 30).take 5 = ["כי", "קא", "אמר", "רב", "בחומשין"]) ∧
    (mayEndMidColumn c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 17).take 13 = ["לא", "יגמור", "באמצע", "הדף", "כדרך", "שגומר", "בחומשין", "אלא", "מקצר", "והולך", "עד", "סוף", "הדף"]) ∧
    (mayEndMidColumn a ≠ mayEndMidColumn b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.EndingMidColumn
