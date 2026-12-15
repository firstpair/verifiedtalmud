import VerifiedTalmud.Catalog
/-! 91a:19–20. Record the need for a bill and the prohibition to the husband separately. None means the interpretation leaves that issue unaddressed. True denotes court instruction and false denotes reliance on witnesses as the basis for remarriage. Both are descriptions of the source relied on. -/
namespace Talmud.TwoConsequencesOfCourtInstruction
open Catalog

def paragraph19 : List String := ["לעולם", "רבי", "שמעון", "היא", "ותריץ", "הכי", "ר\"ש", "אומר", "עשו", "ב\"ד", "בהוראתן", "ככוונת", "איש", "באשה", "[ובעיא", "גט]", "על", "פי", "עדים", "כשלא", "בכוונת", "איש", "באשה", "[ולא", "בעיא", "גט]"]
def paragraph20 : List String := ["רב", "אשי", "אמר", "לענין", "איסורא", "קתני", "והכי", "קאמר", "עשו", "ב\"ד", "בהוראתן", "כזדון", "איש", "באשה", "ומיתסרא", "על", "בעלה", "על", "פי", "עדים", "כשגגת", "איש", "באשה", "ולא", "מיתסרא", "על", "בעלה"]

def words : List String := paragraph19 ++ paragraph20
abbrev consequenceOf (ashi court : Bool) : Option Bool × Option Bool := if ashi then (none,some court) else (some court,none)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["רבי", "שמעון"]) else
  if p = «rav-ashi» then decide ((words.drop 26).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 10 = ["ר\"ש", "אומר", "עשו", "ב\"ד", "בהוראתן", "ככוונת", "איש", "באשה", "[ובעיא", "גט]"] ∧
     (words.drop 16).take 10 = ["על", "פי", "עדים", "כשלא", "בכוונת", "איש", "באשה", "[ולא", "בעיא", "גט]"]) ∧
    (consequenceOf false c = (some c,none)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 26).take 6 = ["רב", "אשי", "אמר", "לענין", "איסורא", "קתני"] ∧
     (words.drop 43).take 10 = ["על", "פי", "עדים", "כשגגת", "איש", "באשה", "ולא", "מיתסרא", "על", "בעלה"]) ∧
    (consequenceOf true c = (none,some true) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoConsequencesOfCourtInstruction
