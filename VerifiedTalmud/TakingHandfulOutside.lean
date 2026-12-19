import VerifiedTalmud.Catalog
/-! 107a:18–20. Exempt. Death. -/
namespace Talmud.TakingHandfulOutside
open Catalog

def paragraph18 : List String := ["והא", "דתנן", "הקומץ", "והמקבל", "דמים", "בחוץ", "פטור", "מנלן", "ומהיכא", "תיתי", "דחייב"]
def paragraph19 : List String := ["תיתי", "משחיטה", "מה", "לשחיטה", "שכן", "נפסלת", "שלא", "לאוכלין", "בפסח"]
def paragraph20 : List String := ["תיתי", "מזריקה", "מה", "לזריקה", "שכן", "זר", "חייב", "עליה", "מיתה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev liable5089 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 5 = ["הקומץ", "והמקבל", "דמים", "בחוץ", "פטור"]) ∧
    (liable5089 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 7 = ["מה", "לזריקה", "שכן", "זר", "חייב", "עליה", "מיתה"]) ∧
    (liable5089 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TakingHandfulOutside
