import VerifiedTalmud.Catalog
/-! 63a:5. The flag records that the forbidden birds they resemble are common in the place. On the resolution, the customs differ exactly when the places differ in the presence of the similar forbidden birds. -/
namespace Talmud.AmeimarLocalCustom
open Catalog

def words : List String := ["אמר", "אמימר", "לקני", "ובטני", "שריין", "שקנאי", "ובטנאי", "מקום", "שנהגו", "לאכול", "אוכלין", "מקום", "שנהגו", "שלא", "לאכול", "אין", "אוכלין", "אטו", "במנהגא", "תליא", "מילתא", "אין", "ולא", "קשיא", "הא", "באתרא", "דשכיחי", "פרס", "ועזניה", "הא", "באתרא", "דלא", "שכיחי", "פרס", "ועזניה"]

abbrev eaten (lookalikesCommon : Bool) := !lookalikesCommon

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 1).take 1 = ["אמימר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «amemar» = true ∧
     (words.drop 24).take 11 = ["הא", "באתרא", "דשכיחי", "פרס", "ועזניה", "הא", "באתרא", "דלא", "שכיחי", "פרס", "ועזניה"]) ∧
    (eaten c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «amemar» = true ∧
     (words.drop 7).take 10 = ["מקום", "שנהגו", "לאכול", "אוכלין", "מקום", "שנהגו", "שלא", "לאכול", "אין", "אוכלין"]) ∧
    (eaten a ≠ eaten b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AmeimarLocalCustom
