import VerifiedTalmud.Catalog
/-! 19a:15–16. The flags mark that the learning was little by little and that it was reviewed. Rava says the Sages know this advice and do not heed it; Rav Naḥman bar Yitzḥak did it, and his learning endured. The flag marks that the hunter is deceitful. The deceitful hunter will neither live nor prolong his days. -/
namespace Talmud.LearningLittleByLittleAndTheDeceitfulHunter
open Catalog

def paragraph15 : List String := ["אמר", "רבא", "ידעי", "רבנן", "להא", "מילתא", "ועברי", "עלה", "אמר", "רב", "נחמן", "בר", "יצחק", "אנא", "עבידתה", "וקיים", "בידי"]
def paragraph16 : List String := ["אמר", "רב", "שיזבי", "משמיה", "דר\"א", "בן", "עזריה", "מאי", "דכתיב", "(משלי", "יב,", "כז)", "לא", "יחרוך", "רמיה", "צידו", "לא", "יחיה", "ולא", "יאריך", "ימים", "צייד", "הרמאי"]

def words : List String := paragraph15 ++ paragraph16
abbrev learningEndures (p : Person) (gradual reviewed : Bool) : Bool := decide (p = «rav-nahman-b-yitzhak») && gradual && reviewed
abbrev knowButTransgress (p : Person) (know heed : Bool) : Bool := decide (p = «rava») && know && !heed
abbrev livesLong (p : Person) (deceitful : Bool) : Bool := decide (p = «rav-sheizvi» ∨ p = «rabbi-elazar-b-azaryah») && !deceitful

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 9).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-sheizvi» then decide ((words.drop 18).take 2 = ["רב", "שיזבי"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 22).take 2 = ["בן", "עזריה"]) else
  false

theorem textualCase (g r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-sheizvi» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 8).take 9 = ["אמר", "רב", "נחמן", "בר", "יצחק", "אנא", "עבידתה", "וקיים", "בידי"]) ∧
    ((learningEndures «rav-nahman-b-yitzhak» g r = true ↔ g = true ∧ r = true) ∧ knowButTransgress «rava» true false = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-sheizvi» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 33).take 7 = ["לא", "יחיה", "ולא", "יאריך", "ימים", "צייד", "הרמאי"]) ∧
    (livesLong «rav-sheizvi» d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.LearningLittleByLittleAndTheDeceitfulHunter
