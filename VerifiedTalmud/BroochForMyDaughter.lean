import VerifiedTalmud.Catalog
/-! 156b:1. Twelve maneh at a hundred dinars each: twelve hundred dinars. The first flag marks a gift by one who is dangerously ill, the second that it was given orally. The Sages upheld her words after she died, so an oral gift by the sick stands. -/
namespace Talmud.BroochForMyDaughter
open Catalog

def words : List String := ["אמרו", "לו", "מעשה", "באמן", "של", "בני", "רוכל", "שהיתה", "חולה", "ואמרה", "תנו", "כבינתי", "לבתי", "והיא", "בשנים", "עשר", "מנה", "ומתה", "וקיימו", "את", "דבריה", "אמר", "להן", "בני", "רוכל", "תקברם", "אמן:"]

abbrev dinars (maneh perManeh : Nat) : Nat := maneh * perManeh
abbrev upheld (dyingGift spoken : Bool) : Bool := dyingGift && spoken

theorem textualCase (m : Nat) :
    ((words.drop 13).take 4 = ["והיא", "בשנים", "עשר", "מנה"]) ∧
    (m = 12 → dinars m 100 = 1200) := by
  refine ⟨by decide, ?_⟩
  unfold dinars
  omega

theorem consequence (s : Bool) :
    ((words.drop 18).take 3 = ["וקיימו", "את", "דבריה"]) ∧
    (upheld true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BroochForMyDaughter
