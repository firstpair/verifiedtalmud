import VerifiedTalmud.Catalog
/-! 40a:10. Yom Kippur bull. Statute. -/
namespace Talmud.StatuteWrittenOfYomKippurBull
open Catalog

def words : List String := ["לפר", "זה", "פר", "יום", "הכפורים", "למאי", "הילכתא", "אי", "לעכב", "פשיטא", "חוקה", "כתיבה", "ביה"]

abbrev statute4549 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["לפר", "זה", "פר", "יום", "הכפורים"]) ∧
    (statute4549 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 3 = ["חוקה", "כתיבה", "ביה"]) ∧
    (statute4549 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StatuteWrittenOfYomKippurBull
