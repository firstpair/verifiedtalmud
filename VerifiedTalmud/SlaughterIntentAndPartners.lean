import VerifiedTalmud.Catalog
/-! 41b:8–9. Each flag after the opinion records a participant’s intent from the first list. Rabbi Shimon accepts the single-person case that the first view rejects. Apply the anonymous ruling to the joint case. Neither participant may intend an offering from the first list. Definite obligations belong to the second list. -/
namespace Talmud.SlaughterIntentAndPartners
open Catalog

def paragraph8 : List String := ["מתני׳", "השוחט", "לשם", "עולה", "לשם", "זבחים", "לשם", "אשם", "תלוי", "לשם", "פסח", "לשם", "תודה", "שחיטתו", "פסולה", "ור\"ש", "מכשיר"]
def paragraph9 : List String := ["שנים", "אוחזין", "בסכין", "ושוחטין", "אחד", "לשום", "אחד", "מכל", "אלו", "ואחד", "לשום", "דבר", "כשר", "שחיטתו", "פסולה", "השוחט", "לשם", "חטאת", "לשם", "אשם", "ודאי", "לשם", "בכור", "לשם", "מעשר", "לשם", "תמורה", "שחיטתו", "כשרה"]

def words : List String := paragraph8 ++ paragraph9
def valid (shimon firstGroup secondGroup : Bool) := shimon || !(firstGroup || secondGroup)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 2 = ["ור\"ש", "מכשיר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 11 = ["לשם", "אשם", "תלוי", "לשם", "פסח", "לשם", "תודה", "שחיטתו", "פסולה", "ור\"ש", "מכשיר"]) ∧
    (valid true true false = true ∧ valid false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (firstGroup secondGroup : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 11 = ["אחד", "לשום", "אחד", "מכל", "אלו", "ואחד", "לשום", "דבר", "כשר", "שחיטתו", "פסולה"] ∧
     (words.drop 33).take 13 = ["לשם", "חטאת", "לשם", "אשם", "ודאי", "לשם", "בכור", "לשם", "מעשר", "לשם", "תמורה", "שחיטתו", "כשרה"]) ∧
    (valid false firstGroup secondGroup = true ↔ firstGroup = false ∧ secondGroup = false) := by
  refine ⟨by decide, ?_⟩
  cases firstGroup <;> cases secondGroup <;> decide

end Talmud.SlaughterIntentAndPartners
