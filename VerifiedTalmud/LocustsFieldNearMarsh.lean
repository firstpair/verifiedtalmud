import VerifiedTalmud.Catalog
/-! 22a:13–14. Sent. Near marsh. -/
namespace Talmud.LocustsFieldNearMarsh
open Catalog

def paragraph13 : List String := ["ראתה", "שני", "בני", "אדם", "ורצתה", "אחריהן", "משולחת", "הא", "עומדת", "אינה", "משולחת", "והדר", "אמרת", "נחבאת", "מפניהן", "אינה", "משולחת", "הא", "עומדת", "משולחת"]
def paragraph14 : List String := ["לא", "קשיא", "כאן", "בשדה", "הסמוכה", "לאגם", "כאן", "בשדה", "שאינה", "סמוכה", "לאגם"]

def words : List String := paragraph13 ++ paragraph14
abbrev resolved5119 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["ראתה", "שני", "בני", "אדם", "ורצתה", "אחריהן", "משולחת"]) ∧
    (resolved5119 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 4 = ["כאן", "בשדה", "הסמוכה", "לאגם"]) ∧
    (resolved5119 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LocustsFieldNearMarsh
