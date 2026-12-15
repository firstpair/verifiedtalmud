import VerifiedTalmud.Catalog
/-! 11b:4–5. A dead heifer cannot stand. Its maintenance classification removes this obstacle under Shimon’s explanation. Other restrictions on redemption are left intact. The standing and valuation requirement applies to altar consecrations. The comparison is specific to this view. -/
namespace Talmud.ShimonOnStandingForValuation
open Catalog

def paragraph4 : List String := ["הרי", "פרה", "דלא", "שכיחא", "ותניא", "פרה", "נפדית", "על", "כל", "פסול", "שבה", "מתה", "תפדה", "נשחטה", "תפדה", "מצא", "אחרת", "נאה", "הימנה", "תפדה", "שחטה", "על", "גבי", "מערכתה", "אין", "לה", "פדייה", "עולמית", "שאני", "פרה", "דקדשי", "בדק", "הבית", "היא"]
def paragraph5 : List String := ["אי", "הכי", "מתה", "או", "נשחטה", "תפדה", "הא", "בעינן", "העמדה", "והערכה", "הא", "מני", "ר\"ש", "היא", "דאמר", "קדשי", "מזבח", "היו", "בכלל", "העמדה", "והערכה", "קדשי", "בדק", "הבית", "לא", "היו", "בכלל", "העמדה", "והערכה"]

def words : List String := paragraph4 ++ paragraph5
inductive Class where | altar | maintenance deriving DecidableEq
abbrev mustStand (c : Class) := decide (c = .altar)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 46).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 4 = ["מתה", "תפדה", "נשחטה", "תפדה"] ∧
     (words.drop 28).take 6 = ["שאני", "פרה", "דקדשי", "בדק", "הבית", "היא"]) ∧
    (mustStand .maintenance = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 49).take 6 = ["קדשי", "מזבח", "היו", "בכלל", "העמדה", "והערכה"] ∧
     (words.drop 55).take 8 = ["קדשי", "בדק", "הבית", "לא", "היו", "בכלל", "העמדה", "והערכה"]) ∧
    (mustStand .altar = true ∧ mustStand .altar ≠ mustStand .maintenance) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShimonOnStandingForValuation
