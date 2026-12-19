import VerifiedTalmud.Catalog
/-! 32b:1–2. In place. Any language. -/
namespace Talmud.SotaPortionAnyLanguage
open Catalog

def paragraph1 : List String := ["ולנו", "במקומן"]
def paragraph2 : List String := ["גמ׳", "פרשת", "סוטה", "מנלן", "דכתיב", "(במדבר", "ה,", "כא)", "ואמר", "הכהן", "לאשה", "בכל", "לשון", "שהוא", "אומר"]

def words : List String := paragraph1 ++ paragraph2
abbrev anyLanguage4276 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ולנו", "במקומן"]) ∧
    (anyLanguage4276 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["פרשת", "סוטה", "מנלן"]) ∧
    (anyLanguage4276 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SotaPortionAnyLanguage
