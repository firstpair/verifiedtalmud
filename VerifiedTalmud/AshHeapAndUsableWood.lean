import VerifiedTalmud.Catalog
/-! 29a:1–3. The preceding clause says the ash heap was retained for adornment during festivals. Compare an assigned removal left undone with a planned exception, holding the observed heap fixed. The usual three woods are all permitted. An otherwise unlisted wood can be permitted without being customary. Keep the eastward opening and ignition space as additional requirements. -/
namespace Talmud.AshHeapAndUsableWood
open Catalog

def paragraph1 : List String := ["לא", "נתעצל", "הכהן", "מלהוציא", "את", "הדשן"]
def paragraph2 : List String := ["החלו", "מעלין", "בגזירין", "לסדר", "את", "המערכה", "וכי", "כל", "העצים", "כשרין", "למערכה", "הן", "כל", "העצים", "כשרין", "למערכה", "חוץ", "משל", "גפן", "ושל", "זית", "אבל", "באלו", "היו", "רגילין", "במרביות", "של", "תאנה", "של", "אגוז", "ושל", "עץ", "שמן"]
def paragraph3 : List String := ["סידר", "את", "המערכה", "גדולה", "מזרחה", "וחזיתה", "מזרחה", "וראשי", "גזירין", "הפנימים", "היו", "נוגעין", "בתפוח", "וריוח", "היה", "בין", "הגזירים", "שהיו", "מציתים", "את", "האליתא", "משם"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context28bp10 : List String := ["החלו", "מעלין", "באפר", "על", "גב", "תפוח", "תפוח", "היה", "באמצע", "המזבח", "פעמים", "שהיו", "עליו", "כשלש", "מאות", "כור", "וברגלים", "לא", "היו", "מדשנין", "אותו", "מפני", "שהוא", "נוי", "למזבח", "ומימיו"]
inductive Wood where
  | vine | olive | fig | nut | oilTree | other
  deriving DecidableEq
def usual : Wood → Bool
  | .fig | .nut | .oilTree => true
  | _ => false
def permitted (w : Wood) := w != .vine && w != .olive
def arranged (east gap : Bool) := east && gap

theorem textualCase (heap festival : Bool) :
    ((words.drop 0).take 6 = ["לא", "נתעצל", "הכהן", "מלהוציא", "את", "הדשן"]) ∧
    (((context28bp10.drop 16).take 10 = ["וברגלים", "לא", "היו", "מדשנין", "אותו", "מפני", "שהוא", "נוי", "למזבח", "ומימיו"]) ∧ ((heap && !festival) = true ↔ heap = true ∧ festival = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases heap <;> cases festival <;> decide

theorem consequence (w : Wood) :
    ((words.drop 22).take 5 = ["חוץ", "משל", "גפן", "ושל", "זית"] ∧
     (words.drop 31).take 8 = ["במרביות", "של", "תאנה", "של", "אגוז", "ושל", "עץ", "שמן"] ∧
     (words.drop 44).take 2 = ["וחזיתה", "מזרחה"] ∧
     (words.drop 52).take 4 = ["וריוח", "היה", "בין", "הגזירים"]) ∧
    ((usual w = true → permitted w = true) ∧ (permitted w = true ∧ usual w = false ↔ w = .other) ∧ arranged true false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AshHeapAndUsableWood
