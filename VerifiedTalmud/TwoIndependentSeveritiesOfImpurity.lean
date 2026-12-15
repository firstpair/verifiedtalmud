import VerifiedTalmud.Catalog
/-! 36b:1–3. Use the lentil quantity and seven-day duration as the two measures in the argument for separate verses. Compare only corpse and creeping-animal impurity without extrapolating a rule for sanctity. -/
namespace Talmud.TwoIndependentSeveritiesOfImpurity
open Catalog

def paragraph1 : List String := ["לאו", "למעוטי", "חיבת", "הקדש", "לא", "חד", "בטומאת", "מת", "וחד", "בטומאת", "שרץ"]
def paragraph2 : List String := ["וצריכי", "דאי", "אשמעינן", "טומאת", "מת", "התם", "הוא", "דבעי", "הכשר", "משום", "דלא", "מטמא", "בכעדשה", "אבל", "שרץ", "דמטמא", "בכעדשה", "אימא", "לא", "ליבעי", "הכשר"]
def paragraph3 : List String := ["ואי", "אשמעינן", "שרץ", "משום", "דלא", "מטמא", "טומאת", "שבעה", "אבל", "מת", "דמטמא", "טומאת", "שבעה", "אימא", "לא", "ליבעי", "הכשר", "צריכא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev lentil (corpse : Bool) := !corpse
abbrev sevenDays (corpse : Bool) := corpse
abbrev dominates (x y : Bool) : Prop := (lentil y = true → lentil x = true) ∧ (sevenDays y = true → sevenDays x = true)

theorem textualCase (c : Bool) :
    ((words.drop 24).take 8 = ["אבל", "שרץ", "דמטמא", "בכעדשה", "אימא", "לא", "ליבעי", "הכשר"] ∧
     (words.drop 40).take 9 = ["אבל", "מת", "דמטמא", "טומאת", "שבעה", "אימא", "לא", "ליבעי", "הכשר"]) ∧
    (¬ dominates c (!c)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 5).take 6 = ["חד", "בטומאת", "מת", "וחד", "בטומאת", "שרץ"] ∧
     (words.drop 49).take 1 = ["צריכא"]) ∧
    (dominates a b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoIndependentSeveritiesOfImpurity
