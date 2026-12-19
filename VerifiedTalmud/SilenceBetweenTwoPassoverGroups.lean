import VerifiedTalmud.Catalog
/-! 99a:1. Assume a known slaughter order and compare mutual appointment with neither side appointing the other. Only the second offering loses its eaters when both sides speak. Count the two otherwise valid offerings that may be eaten. The arithmetic illustrates the advantage in this case without turning the proverb into a rule about every conversation. -/
namespace Talmud.SilenceBetweenTwoPassoverGroups
open Catalog

def words : List String := ["מכאן", "אמרו", "חכמים", "יפה", "שתיקה", "לחכמים", "קל", "וחומר", "לטפשים", "שנאמר", "(משלי", "יז,", "כח)", "אויל", "מחריש", "חכם", "יחשב:"]

def context98bp15 : List String := ["גמ׳", "תנו", "רבנן", "אמר", "להן", "ואמרו", "לו", "אוכל", "מן", "הראשון", "לא", "אמר", "להן", "ולא", "אמרו", "לו", "אינן", "אחראין", "זה", "לזה"]
def edible (reciprocal first : Bool) := !reciprocal || first
def total (r : Bool) := (edible r true).toNat + (edible r false).toNat

theorem textualCase (f : Bool) :
    ((words.drop 0).take 6 = ["מכאן", "אמרו", "חכמים", "יפה", "שתיקה", "לחכמים"]) ∧
    (((context98bp15.drop 3).take 7 = ["אמר", "להן", "ואמרו", "לו", "אוכל", "מן", "הראשון"] ∧ (context98bp15.drop 10).take 10 = ["לא", "אמר", "להן", "ולא", "אמרו", "לו", "אינן", "אחראין", "זה", "לזה"]) ∧ (edible true f ≠ edible false f ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 6).take 3 = ["קל", "וחומר", "לטפשים"] ∧
     (words.drop 13).take 4 = ["אויל", "מחריש", "חכם", "יחשב:"]) ∧
    (((context98bp15.drop 3).take 7 = ["אמר", "להן", "ואמרו", "לו", "אוכל", "מן", "הראשון"] ∧ (context98bp15.drop 10).take 10 = ["לא", "אמר", "להן", "ולא", "אמרו", "לו", "אינן", "אחראין", "זה", "לזה"]) ∧ (total false = 2 ∧ total true = 1 ∧ total false - total true = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SilenceBetweenTwoPassoverGroups
