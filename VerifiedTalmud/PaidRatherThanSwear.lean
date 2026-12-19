import VerifiedTalmud.Catalog
/-! 33b:7. He need not swear. An unpaid guard may swear. -/
namespace Talmud.PaidRatherThanSwear
open Catalog

def words : List String := ["מתני׳", "המפקיד", "אצל", "חבירו", "בהמה", "או", "כלים", "ונגנבו", "או", "שאבדו", "שילם", "ולא", "רצה", "לישבע", "שהרי", "אמרו", "שומר", "חנם", "נשבע", "ויוצא"]

abbrev swear3983 : Bool := false

theorem textualCase  :
    ((words.drop 7).take 7 = ["ונגנבו", "או", "שאבדו", "שילם", "ולא", "רצה", "לישבע"]) ∧
    (swear3983 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["שהרי", "אמרו", "שומר", "חנם", "נשבע", "ויוצא"]) ∧
    (swear3983 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaidRatherThanSwear
