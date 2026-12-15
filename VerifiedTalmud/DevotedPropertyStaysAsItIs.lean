import VerifiedTalmud.Catalog
/-! 5a:16–17. The first flag marks Abaye’s view that forbidden acts take effect, the second a verse calling the item most holy. Redeeming devoted property is not effective. The flags are as before. Only where the verse says it is most holy does the item stay as it is; elsewhere Abaye holds the forbidden act effective. -/
namespace Talmud.DevotedPropertyStaysAsItIs
open Catalog

def paragraph16 : List String := ["והרי", "חרמים", "דאמר", "רחמנא", "(ויקרא", "כז,", "כח)", "לא", "ימכר", "ולא", "יגאל", "ותנן", "חרמי", "כהנים", "אין", "(פודין", "אותם)", "אלא", "נותנין", "לכהן", "אלמא", "לא", "מהני", "תיובתא", "דאביי"]
def paragraph17 : List String := ["אמר", "לך", "שאני", "התם", "דאמ'", "רחמנא", "(ויקרא", "כז,", "כח)", "קודש", "קדשי'", "הוא", "בהווייתו", "יהא"]

def words : List String := paragraph16 ++ paragraph17
abbrev actEffective (abaye mostHoly : Bool) : Bool := abaye && !mostHoly

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 24).take 1 = ["דאביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 20).take 5 = ["אלמא", "לא", "מהני", "תיובתא", "דאביי"]) ∧
    (actEffective a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 34).take 5 = ["קודש", "קדשי'", "הוא", "בהווייתו", "יהא"]) ∧
    (actEffective true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DevotedPropertyStaysAsItIs
