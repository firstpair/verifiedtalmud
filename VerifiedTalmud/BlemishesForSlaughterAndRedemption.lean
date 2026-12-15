import VerifiedTalmud.Catalog
/-! 41a:2–3. The first flag marks one of the listed blemishes, the second a disqualified consecrated animal. With both, it may be redeemed. The first flag marks that slaughter of the firstborn was already taught in the first clause, the second that redemption was already taught. Since slaughter was taught, the clause adds something only if redemption was not yet taught. -/
namespace Talmud.BlemishesForSlaughterAndRedemption
open Catalog

def paragraph2 : List String := ["מתני׳", "על", "אלו", "מומין", "שוחטין", "את", "הבכור", "ופסולי", "המוקדשין", "נפדין", "עליהן:"]
def paragraph3 : List String := ["גמ׳", "הא", "תו", "למה", "לי", "הא", "תנא", "ליה", "רישא", "על", "אלו", "מומין", "שוחטין", "את", "הבכור", "סיפא", "איצטריכא", "פסולי", "המוקדשין", "נפדין", "עליהן", "הא", "נמי", "פשיטא", "מישחט", "שחטינן", "מיפרק", "מיבעיא"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayRedeem (blemish disqualified : Bool) : Bool := blemish && disqualified
abbrev newInClause (slaughterTaught redeemTaught : Bool) : Bool := !slaughterTaught || !redeemTaught

theorem textualCase (d : Bool) :
    ((words.drop 7).take 3 = ["ופסולי", "המוקדשין", "נפדין"]) ∧
    (mayRedeem true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    ((words.drop 16).take 4 = ["הא", "תנא", "ליה", "רישא"]) ∧
    (newInClause true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BlemishesForSlaughterAndRedemption
