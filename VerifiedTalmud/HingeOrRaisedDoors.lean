import VerifiedTalmud.Catalog
/-! 101a:5–6. The flags record a hinge at present and being raised off the ground. Rava reads the first condition as a hinge they once had. The baraita requires both conditions. -/
namespace Talmud.HingeOrRaisedDoors
open Catalog

def paragraph5 : List String := ["אביי", "מתרץ", "לטעמיה", "ורבא", "מתרץ", "לטעמיה", "אביי", "מתרץ", "לטעמיה", "או", "שיש", "להן", "ציר", "או", "שגבוהין", "מן", "הארץ", "רבא", "מתרץ", "לטעמיה", "כשהיה", "להן", "ציר", "או", "שגבוהין", "מן", "הארץ"]
def paragraph6 : List String := ["ת\"ר", "סוכי", "קוצים", "וחבילין", "שהתקינן", "לפירצה", "שבחצר", "בזמן", "שקשורין", "ותלויין", "נועלין", "בהן", "בשבת", "וא\"צ", "לומר", "ביו\"ט"]

def words : List String := paragraph5 ++ paragraph6
abbrev abayeOk (hinge high : Bool) := hinge || high
abbrev lock (tied hanging : Bool) := tied && hanging

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אביי", "מתרץ"]) else
  if p = «rava» then decide ((words.drop 3).take 2 = ["ורבא", "מתרץ"]) else
  false

theorem textualCase (h g : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 8 = ["או", "שיש", "להן", "ציר", "או", "שגבוהין", "מן", "הארץ"]) ∧
    (abayeOk h g = true ↔ h = true ∨ g = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases g <;> decide

theorem consequence (t h : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 6 = ["בזמן", "שקשורין", "ותלויין", "נועלין", "בהן", "בשבת"]) ∧
    (lock t h = true ↔ t = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases h <;> decide

end Talmud.HingeOrRaisedDoors
