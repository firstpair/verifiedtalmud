import VerifiedTalmud.Catalog
/-! 43a:16–17. The flags mark that the semen was uprooted before conversion and the rule that we follow the uprooting. If we follow it, he is pure; if not, impure. Perhaps the rule applies only to be stringent and not here, to be lenient. The question stands unresolved (teiku). -/
namespace Talmud.GentileWhoImmersed
open Catalog

def paragraph16 : List String := ["בעי", "רבא", "עובד", "כוכבים", "שהרהר", "וירד", "וטבל", "מהו"]
def paragraph17 : List String := ["אם", "תמצי", "לומר", "בתר", "עקירה", "אזלינן", "הני", "מילי", "לחומרא", "אבל", "הכא", "דלקולא", "לא", "אמרינן", "או", "דילמא", "לא", "שנא", "תיקו"]

def words : List String := paragraph16 ++ paragraph17
abbrev impureAfter (uprootedBefore followUprooting : Bool) : Bool := !(followUprooting && uprootedBefore)
abbrev appliesUprooting (ruleHolds stringent : Bool) : Bool := ruleHolds && stringent

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בעי", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 2).take 6 = ["עובד", "כוכבים", "שהרהר", "וירד", "וטבל", "מהו"]) ∧
    (impureAfter true true = false ∧ impureAfter true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 6 = ["הני", "מילי", "לחומרא", "אבל", "הכא", "דלקולא"]) ∧
    (appliesUprooting r false = false ∧ appliesUprooting true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.GentileWhoImmersed
