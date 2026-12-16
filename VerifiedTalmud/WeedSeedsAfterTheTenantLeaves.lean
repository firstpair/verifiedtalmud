import VerifiedTalmud.Catalog
/-! 105a:5–7. Measure remaining burden by fallen seeds plus surviving weeds. Payment of the agreed produce does not remove the positive lower bound from seeds. Even complete removal of standing weeds leaves all the seed already shed. This is the final answer after the quality and reputation proposals. -/
namespace Talmud.WeedSeedsAfterTheTenantLeaves
open Catalog

def paragraph5 : List String := ["מתני׳", "המקבל", "שדה", "מחבירו", "ולא", "רצה", "לנכש", "ואמר", "לו", "מה", "איכפת", "לך", "הואיל", "ואני", "נותן", "לך", "את", "חכירך", "אין", "שומעין", "לו", "מפני", "שיכול", "לומר", "לו", "למחר", "אתה", "יוצא", "ממנה", "ומעלת", "לפני", "עשבים:"]
def paragraph6 : List String := ["גמ׳", "אי", "א\"ל", "לבתר", "הכי", "כריבנא", "לה", "אמר", "ליה", "חטי", "מעלייתא", "בעינא", "ואי", "א\"ל", "זביננא", "לך", "חטי", "משוקא", "א\"ל", "חטי", "דארעאי", "בעינא", "ואי", "א\"ל", "מנכישנא", "לך", "שיעור", "מנתיך", "א\"ל", "קא", "מנסבת", "שם", "רע", "לארעאי"]
def paragraph7 : List String := ["והתנן", "מפני", "שמעלת", "לפני", "עשבים", "אלא", "משום", "דא\"ל", "בזרא", "דנפל", "נפל:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev burden136 (fallen standing removed : Nat) := fallen + (standing - removed)

theorem textualCase (seeds weeds removed : Nat) :
    ((words.drop 12).take 6 = ["הואיל", "ואני", "נותן", "לך", "את", "חכירך"] ∧
     (words.drop 25).take 7 = ["למחר", "אתה", "יוצא", "ממנה", "ומעלת", "לפני", "עשבים:"]) ∧
    (0 < seeds → 0 < burden136 seeds weeds removed) := by
  refine ⟨by decide, ?_⟩
  unfold burden136; omega

theorem consequence (weeds removed seeds : Nat) :
    ((words.drop 35).take 4 = ["לבתר", "הכי", "כריבנא", "לה"] ∧
     (words.drop 74).take 3 = ["בזרא", "דנפל", "נפל:"]) ∧
    (weeds ≤ removed → burden136 seeds weeds removed = seeds) := by
  refine ⟨by decide, ?_⟩
  unfold burden136; omega

end Talmud.WeedSeedsAfterTheTenantLeaves
