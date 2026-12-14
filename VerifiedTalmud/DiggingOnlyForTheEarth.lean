import VerifiedTalmud.Catalog
/-! 8a:2–3. The first flag marks a need for the hole, the second that he needs only the earth; needing only the earth, he is exempt, whatever else. Stove ashes (first flag) count as prepared like prepared earth (second flag); the baraita adds that this holds when the stove was lit on the Festival eve. -/
namespace Talmud.DiggingOnlyForTheEarth
open Catalog

def paragraph2 : List String := ["והא", "קא", "עביד", "גומא", "כדר'", "אבא", "דאמר", "ר'", "אבא", "החופר", "גומא", "בשבת", "ואינו", "צריך", "אלא", "לעפרה", "פטור", "עליה:"]
def paragraph3 : List String := ["שאפר", "כירה", "מוכן", "הוא:", "אפר", "כירה", "מאן", "דכר", "שמיה", "אמר", "רבה", "הכי", "קאמר", "ואפר", "כירה", "מוכן", "הוא"]

def words : List String := paragraph2 ++ paragraph3
abbrev liableForDigging (needsHole needsEarthOnly : Bool) := needsHole && !needsEarthOnly
abbrev preparedForCovering (stoveAshes preparedEarth : Bool) := stoveAshes || preparedEarth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 4).take 3 = ["כדר'", "אבא", "דאמר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 27).take 3 = ["אמר", "רבה", "הכי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 9).take 9 = ["החופר", "גומא", "בשבת", "ואינו", "צריך", "אלא", "לעפרה", "פטור", "עליה:"]) ∧
    (liableForDigging h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 31).take 4 = ["ואפר", "כירה", "מוכן", "הוא"]) ∧
    (preparedForCovering true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DiggingOnlyForTheEarth
