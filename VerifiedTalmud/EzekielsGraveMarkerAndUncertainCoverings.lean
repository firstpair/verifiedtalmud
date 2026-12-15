import VerifiedTalmud.Catalog
/-! 57a:8–9. The cited verse supplies the stated reason for care. Test the positive case separately from uncertain coverings. Use a common flag for the two uncertainty cases in the contrast. This test addresses the cited testimony only. -/
namespace Talmud.EzekielsGraveMarkerAndUncertainCoverings
open Catalog

def paragraph8 : List String := ["נאמנין", "על", "ציון", "וכו'", "ואע\"ג", "דמדרבנן", "הוא", "כיון", "דכתיבא", "מזהר", "זהירי", "ביה", "דכתיב", "(יחזקאל", "לט,", "טו)", "וראה", "עצם", "אדם", "ובנה", "אצלו", "ציון"]
def paragraph9 : List String := ["אבל", "אין", "נאמנין", "לא", "על", "הסככות", "וכו'", "סככות", "דתנן", "אלו", "הן", "סככות", "אילן", "המיסך", "על", "הארץ", "פרעות", "דתנן", "אבנים", "פרעות", "היוצאות", "מן", "הגדר"]

def words : List String := paragraph8 ++ paragraph9
abbrev credible (explicitMarker uncertainCover : Bool) := explicitMarker && !uncertainCover

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 13).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «ezekiel» = true ∧
     (words.drop 7).take 5 = ["כיון", "דכתיבא", "מזהר", "זהירי", "ביה"] ∧
     (words.drop 16).take 6 = ["וראה", "עצם", "אדם", "ובנה", "אצלו", "ציון"]) ∧
    (credible true false = true ∧ credible false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «ezekiel» = true ∧
     (words.drop 22).take 7 = ["אבל", "אין", "נאמנין", "לא", "על", "הסככות", "וכו'"] ∧
     (words.drop 34).take 4 = ["אילן", "המיסך", "על", "הארץ"] ∧
     (words.drop 40).take 5 = ["אבנים", "פרעות", "היוצאות", "מן", "הגדר"]) ∧
    (credible m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.EzekielsGraveMarkerAndUncertainCoverings
