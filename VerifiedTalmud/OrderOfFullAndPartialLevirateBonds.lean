import VerifiedTalmud.Catalog
/-! 111b:4–5. In the mishnah’s categories the full bond comes first. Neither the same man nor his brother displaces it through the later act. When the partial bond comes first it is displaced by the full one for either identity of the second actor. -/
namespace Talmud.OrderOfFullAndPartialLevirateBonds
open Catalog

def paragraph4 : List String := ["פקחת", "וחרשת", "בא", "יבם", "על", "הפקחת", "וחזר", "ובא", "על", "החרשת", "או", "שבא", "אחיו", "על", "החרשת", "לא", "פסל", "את", "הפקחת"]
def paragraph5 : List String := ["בא", "יבם", "על", "החרשת", "וחזר", "ובא", "על", "הפקחת", "או", "שבא", "אחיו", "על", "הפקחת", "פסל", "את", "החרשת"]

def words : List String := paragraph4 ++ paragraph5
abbrev displaced135 (fullFirst brother : Bool) := if brother then !fullFirst else !fullFirst

theorem textualCase (b : Bool) :
    ((words.drop 10).take 9 = ["או", "שבא", "אחיו", "על", "החרשת", "לא", "פסל", "את", "הפקחת"]) ∧
    (displaced135 true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 27).take 8 = ["או", "שבא", "אחיו", "על", "הפקחת", "פסל", "את", "החרשת"]) ∧
    (displaced135 false b = true ∧ displaced135 false b ≠ displaced135 true b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OrderOfFullAndPartialLevirateBonds
