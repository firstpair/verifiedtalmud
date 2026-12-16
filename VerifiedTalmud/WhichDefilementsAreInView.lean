import VerifiedTalmud.Catalog
/-! 6b:15. The aligned reference to the mishna supplies awareness at the beginning and end with an intervening lapse. Neither endpoint may be missing. The baraita asks for the source of the restriction to the Temple or its sacrificial foods. Even with the lapse fixed, this target condition remains independent. The derivation is a question here. -/
namespace Talmud.WhichDefilementsAreInView
open Catalog

def words : List String := ["את", "שיש", "בה", "ידיעה", "בתחלה", "וכו':", "ת\"ר", "מנין", "שאין", "הכתוב", "מדבר", "אלא", "בטומאת", "מקדש", "וקדשיו"]

abbrev lapse889 (before during after : Bool) := before && !during && after
abbrev target889 (temple sacred : Bool) := temple || sacred

theorem textualCase (first middle last : Bool) :
    ((words.drop 0).take 5 = ["את", "שיש", "בה", "ידיעה", "בתחלה"]) ∧
    (lapse889 first middle last = true ↔ first = true ∧ middle = false ∧ last = true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases middle <;> cases last <;> decide

theorem consequence (temple sacred : Bool) :
    ((words.drop 7).take 8 = ["מנין", "שאין", "הכתוב", "מדבר", "אלא", "בטומאת", "מקדש", "וקדשיו"]) ∧
    ((lapse889 true false true && target889 temple sacred) = false ↔ temple = false ∧ sacred = false) := by
  refine ⟨by decide, ?_⟩
  cases temple <;> cases sacred <;> decide

end Talmud.WhichDefilementsAreInView
