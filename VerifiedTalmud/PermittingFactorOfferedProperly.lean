import VerifiedTalmud.Catalog
/-! 12a:2–4. The first flag marks intent beyond its time, the second intent outside its place. Time alone makes piggul with karet; place intent spoils it. The four rites are removing, placing, conveying and burning; place intent in one of them means the permitting factor was not offered properly. -/
namespace Talmud.PermittingFactorOfferedProperly
open Catalog

def paragraph2 : List String := ["זה", "הכלל", "כל", "הקומץ", "[או]", "נותן", "בכלי", "המוליך", "המקטיר", "לאכול", "דבר", "שדרכו", "לאכול", "ולהקטיר", "דבר", "שדרכו", "להקטיר", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת", "ובלבד", "שיקריב", "המתיר", "כמצותו"]
def paragraph3 : List String := ["כיצד", "קרב", "המתיר", "כמצותו", "קמץ", "בשתיקה", "נתן", "בכלי", "והוליך", "והקטיר", "חוץ", "לזמנו", "או", "שקמץ", "חוץ", "לזמנו", "נתן", "בכלי", "והוליך", "והקטיר", "בשתיקה", "או", "שקמץ", "ונתן", "בכלי", "והוליך", "והקטיר", "חוץ", "לזמנו", "זהו", "שקרב", "המתיר", "כמצותו"]
def paragraph4 : List String := ["כיצד", "לא", "קרב", "המתיר", "כמצותו", "קמץ", "חוץ", "למקומו", "נתן", "בכלי", "והוליך", "והקטיר", "חוץ", "לזמנו", "או", "שקמץ", "חוץ", "לזמנו", "נתן", "בכלי", "והוליך", "והקטיר", "חוץ", "למקומו", "או", "שקמץ", "נתן", "בכלי", "והוליך", "והקטיר", "חוץ", "למקומו", "זהו", "שלא", "קרב", "המתיר", "כמצותו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev piggul (timeIntent placeIntent : Bool) : Bool := timeIntent && !placeIntent
abbrev rites (removes places conveys burns : Bool) : Nat := (if removes then 1 else 0) + (if places then 1 else 0) + (if conveys then 1 else 0) + (if burns then 1 else 0)

theorem textualCase (t p : Bool) :
    ((words.drop 23).take 10 = ["חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת", "ובלבד", "שיקריב", "המתיר", "כמצותו"]) ∧
    (piggul t p = true ↔ t = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

theorem consequence  :
    ((words.drop 71).take 9 = ["קמץ", "חוץ", "למקומו", "נתן", "בכלי", "והוליך", "והקטיר", "חוץ", "לזמנו"]) ∧
    (rites true true true true = 4 ∧ piggul true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermittingFactorOfferedProperly
