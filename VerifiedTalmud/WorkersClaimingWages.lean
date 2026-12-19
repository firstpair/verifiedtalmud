import VerifiedTalmud.Catalog
/-! 33a:4–5. The flag says whether entry was permitted. Permitted. -/
namespace Talmud.WorkersClaimingWages
open Catalog

def paragraph4 : List String := ["ת\"ר", "פועלים", "שבאו", "לתבוע", "שכרן", "מבעל", "הבית", "ונגחן", "שורו", "של", "בעל", "הבית", "ונשכן", "כלבו", "של", "בעה\"ב", "ומת", "פטור", "אחרים", "אומרים", "רשאין", "פועלין", "לתבוע", "שכרן", "מבעל", "הבית"]
def paragraph5 : List String := ["ה\"ד", "אי", "דשכיח", "במתא", "מ\"ט", "דאחרים", "אי", "דשכיח", "בבית", "מ\"ט", "דת\"ק"]

def words : List String := paragraph4 ++ paragraph5
abbrev exempt4324 (permitted : Bool) : Bool := !permitted

theorem textualCase  :
    ((words.drop 7).take 11 = ["ונגחן", "שורו", "של", "בעל", "הבית", "ונשכן", "כלבו", "של", "בעה\"ב", "ומת", "פטור"]) ∧
    (exempt4324 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 6 = ["אחרים", "אומרים", "רשאין", "פועלין", "לתבוע", "שכרן"]) ∧
    (exempt4324 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorkersClaimingWages
