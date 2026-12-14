import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 23a:7. The flags mark a command stated in the Torah and one resting on the authority of the Sages. Both answers in the paragraph ground the second kind in a verse. Rav Avya derives the authority from the verse against turning aside. The model takes that authority as sufficient. -/
namespace Talmud.HanukkahCommandSource
open Catalog

def words : List String := ["מאי", "מברך", "מברך", "אשר", "קדשנו", "במצותיו", "וצונו", "להדליק", "נר", "של", "חנוכה", "והיכן", "צונו", "רב", "אויא", "אמר", "(דברים", "יז,", "יא)", "מלא", "תסור", "רב", "נחמיה", "אמר", "(דברים", "לב,", "ז)", "שאל", "אביך", "ויגדך", "זקניך", "ויאמרו", "לך"]

abbrev commanded (byTorah bySages : Bool) := byTorah || bySages

def inPassage (p : Person) : Bool :=
  if p = «rav-avya» then decide ((words.drop 14).take 1 = ["אויא"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rav-avya» = true ∧
     (words.drop 6).take 5 = ["וצונו", "להדליק", "נר", "של", "חנוכה"] ∧
     (words.drop 11).take 2 = ["והיכן", "צונו"]) ∧
    (commanded t s = true ↔ t = true ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-avya» = true ∧
     (words.drop 13).take 3 = ["רב", "אויא", "אמר"] ∧
     (words.drop 19).take 2 = ["מלא", "תסור"]) ∧
    (commanded false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HanukkahCommandSource
