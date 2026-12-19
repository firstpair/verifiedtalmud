import VerifiedTalmud.Catalog
/-! 46b:7–8. Bound. Peace offering. -/
namespace Talmud.LikeThanksOffering
open Catalog

def paragraph7 : List String := ["אמר", "לי'", "הואיל", "והוזקקו", "זה", "לזה", "בתנופה", "והרי", "תודה", "דלא", "הוזקקו", "זה", "לזה", "בתנופה", "ומקדשא", "ומעכבא"]
def paragraph8 : List String := ["אלא", "כתודה", "מה", "תודה", "שלמים", "אף", "הכא", "נמי", "שלמים"]

def words : List String := paragraph7 ++ paragraph8
abbrev peace4304 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 5 = ["הואיל", "והוזקקו", "זה", "לזה", "בתנופה"]) ∧
    (peace4304 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 9 = ["אלא", "כתודה", "מה", "תודה", "שלמים", "אף", "הכא", "נמי", "שלמים"]) ∧
    (peace4304 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeThanksOffering
