import VerifiedTalmud.Catalog
/-! 32a:8. The aligned dialogue names Alexander as the questioner. For their advice about power, take distance and cultivated closeness as alternatives. The test concerns complying with advice, without predicting popularity. Alexander couples access to power with doing good for people. Access alone violates the elders’ advice and fails his own condition. -/
namespace Talmud.AlexanderAndTheAdviceOfTheElders
open Catalog

def words : List String := ["אמר", "להן", "מה", "יעביד", "איניש", "ויחיה", "אמרו", "ליה", "ימית", "עצמו", "מה", "יעביד", "איניש", "וימות", "יחיה", "את", "עצמו", "אמר", "להן", "מה", "יעביד", "איניש", "ויתקבל", "על", "ברייתא", "אמרו", "יסני", "מלכו", "ושלטן", "אמר", "להו", "דידי", "טבא", "מדידכו", "ירחם", "מלכו", "ושלטן", "ויעבד", "טיבו", "עם", "בני", "אינשא"]

abbrev elders1453 (close : Bool) := !close
abbrev king1453 (close helps : Bool) := close && helps

def inPassage (p : Person) : Bool :=
  if p = «alexander» then decide ((words.drop 0).take 2 = ["אמר", "להן"]) else
  false

theorem textualCase (c h : Bool) :
    (inPassage «alexander» = true ∧
     (words.drop 19).take 6 = ["מה", "יעביד", "איניש", "ויתקבל", "על", "ברייתא"] ∧
     (words.drop 26).take 3 = ["יסני", "מלכו", "ושלטן"] ∧
     (words.drop 31).take 3 = ["דידי", "טבא", "מדידכו"]) ∧
    (¬ (elders1453 c = true ∧ king1453 c h = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

theorem consequence (c h : Bool) :
    (inPassage «alexander» = true ∧
     (words.drop 34).take 8 = ["ירחם", "מלכו", "ושלטן", "ויעבד", "טיבו", "עם", "בני", "אינשא"]) ∧
    ((elders1453 c = false ∧ king1453 c h = false) ↔ c = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

end Talmud.AlexanderAndTheAdviceOfTheElders
