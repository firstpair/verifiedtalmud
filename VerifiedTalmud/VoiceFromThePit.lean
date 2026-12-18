import VerifiedTalmud.Catalog
/-! 66a:7. The flag says whether they heard his voice. Write and give it. -/
namespace Talmud.VoiceFromThePit
open Catalog

def words : List String := ["מתני׳", "מי", "שהיה", "מושלך", "לבור", "ואמר", "כל", "השומע", "את", "קולו", "יכתוב", "גט", "לאשתו", "הרי", "אלו", "יכתבו", "ויתנו:"]

abbrev write3003 (heardVoice : Bool) : Bool := heardVoice

theorem textualCase  :
    ((words.drop 1).take 12 = ["מי", "שהיה", "מושלך", "לבור", "ואמר", "כל", "השומע", "את", "קולו", "יכתוב", "גט", "לאשתו"]) ∧
    (write3003 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["הרי", "אלו", "יכתבו", "ויתנו:"]) ∧
    (write3003 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VoiceFromThePit
