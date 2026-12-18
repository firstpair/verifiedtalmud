import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 69a:5–8. CLARIFICATION Contrast the original literal inclusion of day three with the explicit clarification excluding it. -/
namespace Talmud.ExtendedCount
open Catalog

def ordinal (reporter teacher : Person) (includeThird : Bool) (n : Nat) :=
  reporter = «rav-yirmeyah-b-abba» ∧ teacher = «rav» ∧ 0 < n ∧ n ≤ 7 ∧ includeThird = false

def day (inclusive : Bool) (n : Nat) := if inclusive then n+2 else n+3

def attribution5 : List String := ["אמר", "רב", "ששת", "אמר", "רב", "ירמיה", "בר", "אבא", "אמר", "רב", "נדה", "שהפרישה", "בטהרה", "בשלישי", "שלה", "סופרתו", "למנין", "שבעה", "נקיים"]

def participant (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((attribution5.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem difference (n : Nat) (h : ordinal «rav-yirmeyah-b-abba» «rav» false n) :
    (participant «rav-sheshet» = true) ∧
    (day false n = day true n + 1 ∧ 4 ≤ day false n ∧ day false n ≤ 10) := by
  refine ⟨by decide, ?_⟩
  unfold ordinal at h; simp [day]; omega

theorem seventh (n : Nat) :
    (participant «rav-sheshet» = true) ∧
    ((ordinal «rav-yirmeyah-b-abba» «rav» false n ∧ day false n = 7) ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  simp [ordinal,day]; omega

end Talmud.ExtendedCount
