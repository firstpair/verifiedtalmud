import VerifiedTalmud.Catalog
import VerifiedTalmud.WomanAndRainExpressions
/-! 8b:4. Check the four words following the question word against the end of the Psalm citation on 8b:3. Record both the comparison to a vault and the claim that rain comes from it. This is an interpretation of the verse. -/
namespace Talmud.ThePoolInTheRainVerse
open Catalog

def words : List String := ["מאי", "פלג", "אלהים", "מלא", "מים", "תנא", "כמין", "קובה", "יש", "ברקיע", "שממנה", "גשמים", "יוצאין"]

abbrev cited1746 := Talmud.WomanAndRainExpressions.paragraph3
abbrev outlet1746 (vault source : Bool) := vault && source

theorem textualCase  :
    ((words.drop 0).take 5 = ["מאי", "פלג", "אלהים", "מלא", "מים"]) ∧
    ((words.drop 1).take 4 = cited1746.drop (cited1746.length - 4)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (source : Bool) :
    ((words.drop 6).take 7 = ["כמין", "קובה", "יש", "ברקיע", "שממנה", "גשמים", "יוצאין"]) ∧
    (outlet1746 true source = true ↔ source = true) := by
  refine ⟨by decide, ?_⟩
  cases source <;> decide

end Talmud.ThePoolInTheRainVerse
