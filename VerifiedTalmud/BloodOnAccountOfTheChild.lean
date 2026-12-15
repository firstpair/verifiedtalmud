import VerifiedTalmud.Catalog
/-! 36b:12–14. “Her blood” means blood on her own account, not on account of a child; blood that comes from labor does not make her a zava. The flag marks blood due to the child (otherwise due to duress). Blood due to a child is followed by a time of purity, while blood due to duress is not; so the exclusion applies exactly where purity follows. -/
namespace Talmud.BloodOnAccountOfTheChild
open Catalog

def paragraph12 : List String := ["מה\"מ", "דת\"ר", "דמה", "דמה", "מחמת", "עצמה", "ולא", "מחמת", "ולד"]
def paragraph13 : List String := ["אתה", "אומר", "מחמת", "ולד", "או", "אינו", "אלא", "מחמת", "אונס", "כשהוא", "אומר", "(ויקרא", "טו,", "כה)", "ואשה", "כי", "יזוב", "זוב", "דמה", "הרי", "אונס", "אמור", "הא", "מה", "אני", "מקיים", "דמה", "דמה", "מחמת", "עצמה", "ולא", "מחמת", "ולד"]
def paragraph14 : List String := ["ומה", "ראית", "לטהר", "את", "הולד", "ולטמא", "באונס", "מטהר", "אני", "בולד", "שיש", "טהרה", "אחריו", "ומטמא", "אני", "באונס", "שאין", "טהרה", "אחריו"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev zavaBlood (dueToChild : Bool) : Bool := !dueToChild
abbrev purityAfter (dueToChild : Bool) : Bool := dueToChild

theorem textualCase  :
    ((words.drop 3).take 6 = ["דמה", "מחמת", "עצמה", "ולא", "מחמת", "ולד"]) ∧
    (zavaBlood true = false ∧ zavaBlood false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 49).take 6 = ["מטהר", "אני", "בולד", "שיש", "טהרה", "אחריו"]) ∧
    (zavaBlood c = !(purityAfter c)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BloodOnAccountOfTheChild
