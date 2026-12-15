import VerifiedTalmud.Catalog
/-! 15b:9–10. The mishna lists a non-priest, an acute mourner, one who immersed that day and others: any of them disqualifies the collection. The flags mark a priest and full fitness. Paragraph numbers follow the Hebrew, which has the chapter-closing line at 15b:8. The first tanna disqualifies collection with the left hand; ר״ש in the mishna is Rabbi Shimon (shimon-bar-yochai), who deems it fit. The flag marks the left hand. -/
namespace Talmud.LeftHandReceptionAndRabbiShimon
open Catalog

def paragraph9 : List String := ["מתני׳", "כל", "הזבחים", "שקבלו", "דמן", "זר", "אונן", "טבול", "יום", "ומחוסר", "כפורים", "ומחוסר", "בגדים", "שלא", "רחץ", "ידים", "ורגלים", "ערל", "טמא", "יושב", "עומד", "על", "גבי", "כלים", "על", "גבי", "בהמה", "על", "גבי", "רגלי", "חברו", "פסל"]
def paragraph10 : List String := ["קבל", "בשמאל", "פסל", "ר\"ש", "מכשיר:"]

def words : List String := paragraph9 ++ paragraph10
abbrev fitReceiver (priest pure : Bool) : Bool := priest && pure
abbrev leftFit (p : Person) (leftHand : Bool) : Bool := !leftHand || decide (p = «shimon-bar-yochai»)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 35).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 8 = ["כל", "הזבחים", "שקבלו", "דמן", "זר", "אונן", "טבול", "יום"]) ∧
    (fitReceiver false p = false ∧ fitReceiver true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 32).take 4 = ["קבל", "בשמאל", "פסל", "ר\"ש"]) ∧
    (leftFit «shimon-bar-yochai» l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LeftHandReceptionAndRabbiShimon
