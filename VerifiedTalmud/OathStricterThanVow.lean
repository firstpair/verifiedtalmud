import VerifiedTalmud.Catalog
/-! 16b:1–2. Asked. Oaths stricter. -/
namespace Talmud.OathStricterThanVow
open Catalog

def paragraph1 : List String := ["גמ׳", "חומר", "מכלל", "דנדר", "הוא", "והא", "מותר", "קתני"]
def paragraph2 : List String := ["אסיפא", "דאידך", "בבא", "קתני", "שבועה", "שאיני", "ישן", "שאיני", "מדבר", "שאיני", "מהלך", "אסור", "זה", "חומר", "בשבועות", "מבנדרים:"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden5583 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["חומר", "מכלל", "דנדר", "הוא"]) ∧
    (forbidden5583 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 4 = ["זה", "חומר", "בשבועות", "מבנדרים:"]) ∧
    (forbidden5583 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathStricterThanVow
