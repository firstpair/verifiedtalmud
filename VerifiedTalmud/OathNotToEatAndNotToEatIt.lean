import VerifiedTalmud.Catalog
/-! 27b:10–11. One: “I will not eat” already covers the loaf, so “I will not eat it” adds nothing. Two: after “I will not eat it”, the general “I will not eat” adds the other foods, so eating the loaf incurs both. -/
namespace Talmud.OathNotToEatAndNotToEatIt
open Catalog

def paragraph10 : List String := ["גמ׳", "למה", "לי", "למיתני", "שבועה", "שלא", "אוכל", "שבועה", "שלא", "אוכלנה"]
def paragraph11 : List String := ["הא", "קמ\"ל", "טעמא", "דאמר", "שלא", "אוכל", "והדר", "אמר", "שלא", "אוכלנה", "דלא", "מיחייב", "אלא", "חדא", "אבל", "אמר", "שלא", "אוכלנה", "והדר", "אמר", "שלא", "אוכל", "מיחייב", "תרתי"]

def words : List String := paragraph10 ++ paragraph11
abbrev liabilities (generalFirst : Bool) : Nat := if generalFirst then 1 else 2

theorem textualCase  :
    ((words.drop 4).take 6 = ["שבועה", "שלא", "אוכל", "שבועה", "שלא", "אוכלנה"]) ∧
    (liabilities true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 2 = ["מיחייב", "תרתי"]) ∧
    (liabilities false = 2 ∧ liabilities false = liabilities true + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathNotToEatAndNotToEatIt
