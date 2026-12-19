import VerifiedTalmud.Catalog
/-! 28a:1–2. Roll over. Asked. -/
namespace Talmud.RollingOverOathFortiori
open Catalog

def paragraph1 : List String := ["שלא", "ניתנה", "להתבע", "בעד", "אחד", "מגלגלין", "ממון", "שניתן", "להתבע", "בעד", "אחד", "אינו", "דין", "שמגלגלין"]
def paragraph2 : List String := ["אשכחן", "בודאי", "ספק", "מנלן"]

def words : List String := paragraph1 ++ paragraph2
abbrev rolled5613 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 7 = ["שניתן", "להתבע", "בעד", "אחד", "אינו", "דין", "שמגלגלין"]) ∧
    (rolled5613 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["אשכחן", "בודאי", "ספק", "מנלן"]) ∧
    (rolled5613 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RollingOverOathFortiori
