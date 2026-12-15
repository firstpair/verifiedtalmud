import VerifiedTalmud.Catalog
/-! 84a:16–17. True denotes the ox passage about damage. False denotes the passage about a human death. Keep the shared expression fixed. The counterargument prioritizes the kind of subject. The two proposed criteria point in opposite directions and leave the priority question open. -/
namespace Talmud.TwoAxesOfTheTahatAnalogy
open Catalog

def paragraph16 : List String := ["מאי", "חזית", "דילפת", "תחת", "תחת", "משור", "נילף", "תחת", "תחת", "מאדם", "דכתיב", "(שמות", "כא,", "כג)", "ונתת", "נפש", "תחת", "נפש", "מה", "להלן", "ממש", "אף", "כאן", "ממש"]
def paragraph17 : List String := ["אמרי", "דנין", "נזקין", "מנזקין", "ואין", "דנין", "נזקין", "ממיתה", "אדרבה", "דנין", "אדם", "מאדם", "ואין", "דנין", "אדם", "מבהמה"]

def words : List String := paragraph16 ++ paragraph17
abbrev preferred (byDamage oxSource : Bool) := byDamage == oxSource

theorem textualCase (o : Bool) :
    ((words.drop 25).take 7 = ["דנין", "נזקין", "מנזקין", "ואין", "דנין", "נזקין", "ממיתה"]) ∧
    (preferred true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 32).take 8 = ["אדרבה", "דנין", "אדם", "מאדם", "ואין", "דנין", "אדם", "מבהמה"]) ∧
    (preferred false o = !preferred true o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoAxesOfTheTahatAnalogy
