import VerifiedTalmud.Catalog
/-! 43b:11–12. The first entry tracks the personal condition discussed here. The second records the rule about the substance once emitted. Other requirements are grouped separately. For a qualifying discharge already emitted, the separate teaching about the substance does not require establishing every further condition for the person. -/
namespace Talmud.EmergenceAndTheImpurityOfTheDischarge
open Catalog

def paragraph11 : List String := ["ולמאן", "דנפקא", "ליה", "תרוייהו", "(ויקרא", "טו", ")", "מזאת", "תהיה", "טומאתו", "בזובו", "(ויקרא", "טו,", "ב)", "איש", "איש", "כי", "יהיה", "זב", "מבשרו", "מאי", "עביד", "ליה", "מבעי", "ליה", "עד", "שיצא", "מבשרו"]
def paragraph12 : List String := ["זובו", "טמא", "למה", "לי", "לימד", "על", "הזוב", "שהוא", "טמא"]

def words : List String := paragraph11 ++ paragraph12
abbrev readings121 (emerged otherConditions : Bool) := (emerged && otherConditions,emerged)

theorem textualCase (c : Bool) :
    ((words.drop 20).take 8 = ["מאי", "עביד", "ליה", "מבעי", "ליה", "עד", "שיצא", "מבשרו"]) ∧
    ((readings121 false c).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 28).take 9 = ["זובו", "טמא", "למה", "לי", "לימד", "על", "הזוב", "שהוא", "טמא"]) ∧
    ((readings121 true c).2 = true ∧ (readings121 true c).1 = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.EmergenceAndTheImpurityOfTheDischarge
