import VerifiedTalmud.Catalog
/-! 14a:13–14. Trees then land. Not. -/
namespace Talmud.TreesThenLandRedeemed
open Catalog

def paragraph13 : List String := ["ולא", "עוד", "אלא", "אפי'", "הקדיש", "אילנותיו", "ואח\"כ", "הקדיש", "קרקע", "כשהוא", "פודה", "פודה", "את", "האילנות", "בשוויהן", "וחוזר", "ופודה", "קרקע", "בית", "זרע", "חומר", "שעורים", "בחמשים", "שקל", "כסף"]
def paragraph14 : List String := ["וכי", "תימא", "הכא", "נמי", "פודה", "וחוזר", "ופודה", "הא", "מדסיפא", "פודה", "וחוזר", "ופודה", "מכלל", "דרישא", "לא"]

def words : List String := paragraph13 ++ paragraph14
abbrev separate5299 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 7 = ["פודה", "את", "האילנות", "בשוויהן", "וחוזר", "ופודה", "קרקע"]) ∧
    (separate5299 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 3 = ["מכלל", "דרישא", "לא"]) ∧
    (separate5299 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreesThenLandRedeemed
