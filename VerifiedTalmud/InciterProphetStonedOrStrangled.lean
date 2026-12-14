import VerifiedTalmud.Catalog
/-! 89b:15–17. The first flag marks the Rabbis’ view, the second the analogy of “inciting” from the inciter, who is stoned. The first flag marks an unspecified death, the second Rabbi Shimon’s view, which reads it as strangulation. -/
namespace Talmud.InciterProphetStonedOrStrangled
open Catalog

def paragraph15 : List String := ["תנו", "רבנן", "נביא", "שהדיח", "בסקילה", "רבי", "שמעון", "אומר", "בחנק", "מדיחי", "עיר", "הנדחת", "בסקילה", "רבי", "שמעון", "אומר", "בחנק"]
def paragraph16 : List String := ["נביא", "שהדיח", "בסקילה", "מ\"ט", "דרבנן", "אתיא", "הדחה", "הדחה", "ממסית", "מה", "להלן", "בסקילה", "אף", "כאן", "בסקילה"]
def paragraph17 : List String := ["ור\"ש", "מיתה", "כתיבא", "ביה", "וכל", "מיתה", "האמורה", "בתורה", "סתם", "אינה", "אלא", "חנק"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev stoned (rabbisView analogyFromInciter : Bool) := rabbisView && analogyFromInciter
abbrev strangled (unspecifiedDeath simeonView : Bool) := unspecifiedDeath && simeonView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 4 = ["רבי", "שמעון", "אומר", "בחנק"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 4 = ["אתיא", "הדחה", "הדחה", "ממסית"]) ∧
    (stoned true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 36).take 8 = ["וכל", "מיתה", "האמורה", "בתורה", "סתם", "אינה", "אלא", "חנק"]) ∧
    (strangled true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.InciterProphetStonedOrStrangled
