import VerifiedTalmud.Catalog
/-! 45a:1–2. Asked. Neither prevents the other. -/
namespace Talmud.RamsDoNotPreventEachOther
open Catalog

def paragraph1 : List String := ["אילים", "דהיכא", "אי", "דהנהו", "דאיל", "הוא", "אי", "דעצרת", "דתורת", "כהנים", "הויה", "כתיב", "בהו"]
def paragraph2 : List String := ["לעולם", "דעצרת", "דתורת", "כהנים", "והכי", "קאמר", "לא", "אילים", "דתורת", "כהנים", "מעכבי", "ליה", "לאיל", "דחומש", "הפקודים", "ולא", "איל", "דחומש", "הפקודים", "מעכב", "להו", "לאילים", "דתורת", "כהנים"]

def words : List String := paragraph1 ++ paragraph2
abbrev prevents3730 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["אילים", "דהיכא"]) ∧
    (prevents3730 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 9 = ["לא", "אילים", "דתורת", "כהנים", "מעכבי", "ליה", "לאיל", "דחומש", "הפקודים"]) ∧
    (prevents3730 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RamsDoNotPreventEachOther
