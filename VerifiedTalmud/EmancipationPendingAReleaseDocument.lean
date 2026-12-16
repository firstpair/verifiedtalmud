import VerifiedTalmud.Catalog
/-! 24b:6. Represent the first tanna’s explanation with a release flag and a distinct flag for receiving the required document. Assume prior eligibility in the priest’s household. Permission while awaiting the document changes only the intermediate case. -/
namespace Talmud.EmancipationPendingAReleaseDocument
open Catalog

def words : List String := ["אלא", "לת\"ק", "אי", "כי", "אמר", "אי", "אפשי", "בהן", "כל", "המחזיק", "בהן", "זכה", "בהן", "הכא", "דאמר", "שני", "אי", "אפשי", "בהן", "הוו", "להו", "זרים", "וקאכלי", "זרים", "תרומה", "קסבר", "המפקיר", "עבדו", "יצא", "לחירות", "וצריך", "גט", "שחרור", "מרבו", "וקסבר", "מעוכב", "לגט", "שחרור", "אוכל", "בתרומה:"]

abbrev pending171 (released written : Bool) := released && !written
abbrev permitted171 (released written exception : Bool) := !released || (pending171 released written && exception)

theorem textualCase (r w : Bool) :
    ((words.drop 26).take 8 = ["המפקיר", "עבדו", "יצא", "לחירות", "וצריך", "גט", "שחרור", "מרבו"]) ∧
    (pending171 r w = true ↔ r = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

theorem consequence (r w : Bool) :
    ((words.drop 34).take 6 = ["וקסבר", "מעוכב", "לגט", "שחרור", "אוכל", "בתרומה:"]) ∧
    (permitted171 r w true ≠ permitted171 r w false ↔ pending171 r w = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

end Talmud.EmancipationPendingAReleaseDocument
