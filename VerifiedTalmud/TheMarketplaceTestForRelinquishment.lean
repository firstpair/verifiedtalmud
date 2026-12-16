import VerifiedTalmud.Catalog
/-! 64b:14. Within the class described in this baraita, public Sabbath observance distinguishes who may relinquish rights in a shared domain. Keep the proposed outcome fixed and vary the public conduct specified by the text. Exactly one row accepts that outcome. -/
namespace Talmud.TheMarketplaceTestForRelinquishment
open Catalog

def words : List String := ["וכדתניא", "ישראל", "מומר", "משמר", "שבתו", "בשוק", "מבטל", "רשות", "שאין", "משמר", "שבתו", "בשוק", "אין", "מבטל", "רשות", "מפני", "שאמרו", "ישראל", "נותן", "רשות", "ומבטל", "רשות"]

abbrev agrees113 (publicObservance mayRelinquish : Bool) := publicObservance == mayRelinquish

theorem textualCase (p r : Bool) :
    ((words.drop 3).take 5 = ["משמר", "שבתו", "בשוק", "מבטל", "רשות"] ∧
     (words.drop 8).take 7 = ["שאין", "משמר", "שבתו", "בשוק", "אין", "מבטל", "רשות"]) ∧
    (agrees113 p r = true ↔ (p = true ∧ r = true) ∨ (p = false ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 6).take 2 = ["מבטל", "רשות"] ∧
     (words.drop 12).take 3 = ["אין", "מבטל", "רשות"]) ∧
    (agrees113 true r = !(agrees113 false r)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheMarketplaceTestForRelinquishment
