import VerifiedTalmud.Catalog
/-! 34a:9–10. The first flag marks prohibitions that take effect simultaneously, the second Rabbi Shimon’s view. On his view liability for every prohibition needs them to take effect at once. Rabbi Shimon is the Tanna Rabbi Shimon bar Yoḥai. The first flag marks that the men appointed one agent, the second that the women appointed one; when the agents meet, every betrothal takes effect at the same moment. -/
namespace Talmud.AllProhibitionsAtOnceThroughAgents
open Catalog

def paragraph9 : List String := ["ואי", "בעית", "אימא", "באיסור", "בת", "אחת", "ואליבא", "דר'", "שמעון"]
def paragraph10 : List String := ["בשלמא", "כולהו", "משכחת", "להו", "דשוינהו", "שליח", "ושוו", "אינהו", "שליח", "ופגע", "שליח", "בשליח", "אלא", "נדות", "היכי", "משכחת", "לה"]

def words : List String := paragraph9 ++ paragraph10
abbrev liableAll (simultaneous rShimonView : Bool) : Bool := simultaneous || !rShimonView
abbrev atOnce (oneAgentForMen oneAgentForWomen : Bool) : Bool := oneAgentForMen && oneAgentForWomen

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 2 = ["דר'", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 3 = ["באיסור", "בת", "אחת"]) ∧
    (liableAll s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 3 = ["ופגע", "שליח", "בשליח"]) ∧
    (atOnce true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AllProhibitionsAtOnceThroughAgents
