import VerifiedTalmud.Catalog
/-! 82b:4–6. The two cases compare leaving the permitted area with entering the interior. No other disqualification is assumed. The cited limitation singles out blood in this context. The attempted extension to meat fails. -/
namespace Talmud.EnteringAndLeavingTheDesignatedArea
open Catalog

def paragraph4 : List String := ["בשר", "[היוצא", "לחוץ", "פסול]", "הנכנס", "לפנים", "כשר"]
def paragraph5 : List String := ["שיהא", "בדין", "שפסול", "ומה", "במקום", "שלא", "פסל", "דם", "שבחוץ", "את", "שבפנים", "בשר", "היוצא", "לחוץ", "פסול", "מקום", "שפסל", "דם", "שבפנים", "את", "שבחוץ", "בשר", "הנכנס", "בפנים", "אינו", "דין", "שיפסול"]
def paragraph6 : List String := ["הרי", "הוא", "אומר", "מדמה", "דמה", "ולא", "בשר"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev meat127 (outward : Bool) := !outward
abbrev inward127 (blood : Bool) := !blood

theorem textualCase  :
    ((words.drop 0).take 7 = ["בשר", "[היוצא", "לחוץ", "פסול]", "הנכנס", "לפנים", "כשר"]) ∧
    (meat127 true = false ∧ meat127 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 37).take 4 = ["מדמה", "דמה", "ולא", "בשר"]) ∧
    (inward127 b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.EnteringAndLeavingTheDesignatedArea
