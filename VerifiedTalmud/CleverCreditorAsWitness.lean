import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 46b:1–2. The first flag records that the seized goods were handed back for valuation, the second that a new valuation is needed. He replies to Rav Ashi that the goods were already valued, so no new valuation is needed. -/
namespace Talmud.CleverCreditorAsWitness
open Catalog

def paragraph1 : List String := ["ראה", "תניא"]
def paragraph2 : List String := ["אמר", "רב", "אשי", "ואי", "חכים", "משוי", "ליה", "ראה", "דאמר", "ליה", "אמאי", "תפיסת", "ליה", "לאו", "משום", "דאית", "לך", "גבאי", "השתא", "אפקינהו", "ושימינהו", "שקול", "את", "דידך", "ואשקול", "אנא", "דידי", "א\"ל", "רב", "אחא", "בריה", "דרב", "אויא", "לרב", "אשי", "מצי", "א\"ל", "לא", "צריכנא", "לשומא", "דידך", "כבר", "שמוה", "קמאי", "דקמך:"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayTestify (returned needsNewValuation : Bool) := returned && needsNewValuation

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["רב", "אשי"]) else
  if p = «rav-avya» then decide ((words.drop 33).take 2 = ["דרב", "אויא"]) else
  false

theorem textualCase (r n : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-avya» = true ∧
     (words.drop 20).take 9 = ["השתא", "אפקינהו", "ושימינהו", "שקול", "את", "דידך", "ואשקול", "אנא", "דידי"]) ∧
    (mayTestify r n = true ↔ r = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases n <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-avya» = true ∧
     (words.drop 39).take 8 = ["לא", "צריכנא", "לשומא", "דידך", "כבר", "שמוה", "קמאי", "דקמך:"]) ∧
    (mayTestify r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CleverCreditorAsWitness
