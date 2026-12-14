import VerifiedTalmud.Catalog
/-! 17b:5–6. Ordinary entry requires both the usual direction and sufficient extent. Whole presence entails sufficient extent. Rava adds the independent analogy with objects inside. For a backward entrant compare leaving a part outside with crossing completely. The ordinary extent test alone cannot distinguish these outcomes. -/
namespace Talmud.RavaWholeHouseEntry
open Catalog

def paragraph5 : List String := ["א\"ר", "אושעיא", "בעינא", "דאימא", "מילתא", "ומסתפינא", "מחבריא", "הנכנס", "לבית", "המנוגע", "דרך", "אחוריו", "ואפילו", "כולו", "חוץ", "מחוטמו", "טהור", "דכתיב", "(ויקרא", "יד,", "מו)", "והבא", "אל", "הבית", "דרך", "ביאה", "אסרה", "תורה"]
def paragraph6 : List String := ["ומסתפינא", "מחבריא", "אי", "הכי", "כולו", "נמי", "אמר", "רבא", "כולו", "לא", "גרע", "מכלים", "שבבית", "דכתיב", "(ויקרא", "יד,", "לו)", "ולא", "יטמא", "כל", "אשר", "בבית"]

def words : List String := paragraph5 ++ paragraph6
abbrev byEntry (normal enough : Bool) := normal && enough
abbrev byPresence (normal enough whole : Bool) := byEntry normal enough || whole

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 1).take 1 = ["אושעיא"]) else
  if p = «rava» then decide ((words.drop 35).take 1 = ["רבא"]) else
  false

theorem textualCase (normal enough whole : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 5 = ["הנכנס", "לבית", "המנוגע", "דרך", "אחוריו"] ∧
     (words.drop 34).take 7 = ["אמר", "רבא", "כולו", "לא", "גרע", "מכלים", "שבבית"]) ∧
    ((whole = true → enough = true) → (byEntry normal enough ≠ byPresence normal enough whole ↔ normal = false ∧ whole = true)) := by
  refine ⟨by decide, ?_⟩
  cases normal <;> cases enough <;> cases whole <;> decide

theorem consequence (e w : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 5 = ["ואפילו", "כולו", "חוץ", "מחוטמו", "טהור"]) ∧
    (byPresence false e w ≠ byEntry false e ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

end Talmud.RavaWholeHouseEntry
