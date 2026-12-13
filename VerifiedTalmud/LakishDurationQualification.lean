import VerifiedTalmud.Catalog
/-! 41b:7–8. In the tissue-only case the discussion retains impurity until evening and rejects the seven-day reading. The two categories here refer to duration, not to whether impurity is present at a particular hour. Limit the model to the two grounds distinguished in the reply to the report of Reish Lakish. With neither ground present this model supplies no duration. -/
namespace Talmud.LakishDurationQualification
open Catalog

def paragraph7 : List String := ["אמר", "ריש", "לקיש", "משום", "רבי", "יהודה", "נשיאה", "מקור", "שנעקר", "ונפל", "לארץ", "טמאה", "שנאמר", "(יחזקאל", "טז,", "לו)", "יען", "השפך", "נחושתך", "ותגלי", "ערותך"]
def paragraph8 : List String := ["למאי", "אילימא", "לטומאת", "שבעה", "דם", "אמר", "רחמנא", "ולא", "חתיכה", "אלא", "לטומאת", "ערב"]

def words : List String := paragraph7 ++ paragraph8
def seventh (blood : Bool) := blood
def evening (blood tissue : Bool) := tissue && !blood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 25).take 5 = ["דם", "אמר", "רחמנא", "ולא", "חתיכה"] ∧
     (words.drop 30).take 3 = ["אלא", "לטומאת", "ערב"]) ∧
    ((evening b true = true ∧ seventh b = false) ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 2 = ["לטומאת", "שבעה"] ∧
     (words.drop 28).take 2 = ["ולא", "חתיכה"] ∧
     (words.drop 31).take 2 = ["לטומאת", "ערב"]) ∧
    ((seventh b = false ∧ evening b t = false) ↔ b = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases t <;> decide

end Talmud.LakishDurationQualification
