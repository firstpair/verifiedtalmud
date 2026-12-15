import VerifiedTalmud.Catalog
/-! 79a:4–5. The baraita first reads the doubled verb as silence meant to annoy, which does not ratify. The flags mark silence and intent to annoy. The end of the verse speaks of silence meant to ratify, which ratifies the vow; silence to annoy is left for the first phrase, and the objection stands. -/
namespace Talmud.SilentToAnnoyAndSilentToRatify
open Catalog

def paragraph4 : List String := ["מתיב", "רב", "כהנא", "(במדבר", "ל,", "טו)", "ואם", "החרש", "יחריש", "לה", "אישה", "וגו'", "בשותק", "על", "מנת", "למיקט", "הכתוב", "מדבר", "אתה", "אומר", "בשותק", "על", "מנת", "למיקט", "או", "אינו", "אלא", "בשותק", "על", "מנת", "לקיים"]
def paragraph5 : List String := ["כשהוא", "אומר", "(במדבר", "ל,", "טו)", "כי", "החריש", "לה", "הרי", "בשותק", "על", "מנת", "לקיים", "הכתוב", "מדבר", "הא", "מה", "אני", "מקיים", "אם", "החרש", "יחריש", "לה", "אישה", "בשותק", "על", "מנת", "למיקט", "הכתוב", "מדבר", "תיובתא"]

def words : List String := paragraph4 ++ paragraph5
abbrev ratified (silent toAnnoy : Bool) : Bool := silent && !toAnnoy

theorem textualCase  :
    ((words.drop 12).take 6 = ["בשותק", "על", "מנת", "למיקט", "הכתוב", "מדבר"]) ∧
    (ratified true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 39).take 7 = ["הרי", "בשותק", "על", "מנת", "לקיים", "הכתוב", "מדבר"]) ∧
    (ratified true false = true ∧ ratified false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SilentToAnnoyAndSilentToRatify
