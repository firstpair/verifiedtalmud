import VerifiedTalmud.Catalog
/-! 45b:1–3. The third flag selects the strict view, which Rabbi Yosei son of Rabbi Yehuda shares. Only a tree planted for idolatry is forbidden in his view. -/
namespace Talmud.TreePlantedAndLaterWorshipped
open Catalog

def paragraph1 : List String := ["והכא", "באילן", "שנטעו", "ולבסוף", "עבדו", "קמיפלגי", "ת\"ק", "סבר", "אילן", "שנטעו", "ולבסוף", "עבדו", "מותר", "ורבי", "יוסי", "הגלילי", "סבר", "אילן", "שנטעו", "ולבסוף", "עבדו", "אסור"]
def paragraph2 : List String := ["ממאי", "מדקתני", "סיפא", "מפני", "מה", "אשירה", "אסורה", "מפני", "שיש", "בה", "תפיסת", "ידי", "אדם", "וכל", "שיש", "בו", "תפיסת", "ידי", "אדם", "אסור", "וכל", "שיש", "בו", "תפיסת", "אדם", "לאתויי", "מאי", "לאו", "לאתויי", "אילן", "שנטעו", "ולבסוף", "עבדו"]
def paragraph3 : List String := ["ואף", "רבי", "יוסי", "בר'", "יהודה", "סבר", "אילן", "שנטעו", "ולבסוף", "עבדו", "אסור", "דתניא", "רבי", "יוסי", "בר'", "יהודה", "אומר", "מתוך", "שנאמר", "אלהיהם", "על", "ההרים", "ולא", "ההרים", "אלהיהם", "אלהיהם", "על", "הגבעות", "ולא", "גבעות", "אלהיהם", "שומע", "אני", "תחת", "כל", "עץ", "רענן", "אלהיהם", "ולא", "רענן", "אלהיהם"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev treeForbidden (plantedForIdolatry worshippedLater strictView : Bool) := plantedForIdolatry || (worshippedLater && strictView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 13).take 4 = ["ורבי", "יוסי", "הגלילי", "סבר"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 67).take 5 = ["רבי", "יוסי", "בר'", "יהודה", "אומר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 13).take 9 = ["ורבי", "יוסי", "הגלילי", "סבר", "אילן", "שנטעו", "ולבסוף", "עבדו", "אסור"]) ∧
    (treeForbidden false w true = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p w : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 7).take 6 = ["סבר", "אילן", "שנטעו", "ולבסוף", "עבדו", "מותר"]) ∧
    (treeForbidden p w false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

end Talmud.TreePlantedAndLaterWorshipped
