import VerifiedTalmud.Catalog
/-! 23a:13. Anyone, with the stated exceptions; a person with none of the three flags is fit. The flags mark a deaf-mute, a minor and a blind person; any one disqualifies (the imbecile and the gentile are excluded too). -/
namespace Talmud.WhoMayBringTheBillOfDivorce
open Catalog

def words : List String := ["מתני׳", "הכל", "כשרין", "להביא", "את", "הגט", "חוץ", "מחרש", "שוטה", "וקטן", "וסומא", "ועובד", "כוכבים"]

abbrev fitAgent (deafMute minor blind : Bool) : Bool := !deafMute && !minor && !blind

theorem textualCase  :
    ((words.drop 1).take 5 = ["הכל", "כשרין", "להביא", "את", "הגט"]) ∧
    (fitAgent false false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d m b : Bool) :
    ((words.drop 6).take 5 = ["חוץ", "מחרש", "שוטה", "וקטן", "וסומא"]) ∧
    (fitAgent true m b = false ∧ fitAgent d true b = false ∧ fitAgent d m true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> cases b <;> decide

end Talmud.WhoMayBringTheBillOfDivorce
