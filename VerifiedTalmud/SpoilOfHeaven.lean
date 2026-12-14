import VerifiedTalmud.Catalog
/-! 112b:7–8. The flags record absence of a blemish and being eaten under the ordinary rules of one’s cattle. Ravina, whose namesakes are not distinguished here, excludes animals eaten only under the rules of firstborn and tithe. -/
namespace Talmud.SpoilOfHeaven
open Catalog

def paragraph7 : List String := ["ר\"ש", "אומר", "בהמתך", "ולא", "בהמת", "בכור", "ומעשר:", "במאי", "עסקינן", "אילימא", "בתמימין", "שלל", "שמים", "הוא", "אלא", "בבעלי", "מומין", "שללה", "נינהו"]
def paragraph8 : List String := ["אמר", "רבינא", "לעולם", "בבעלי", "מומין", "ומי", "שנאכל", "בתורת", "בהמתך", "יצאו", "אלו", "שאין", "נאכלין", "בתורת", "בהמתך", "אלא", "בתורת", "בכור", "ומעשר", "דשלל", "שמים", "נינהו"]

def words : List String := paragraph7 ++ paragraph8
abbrev heavens (unblemished eatenAsOrdinary : Bool) := unblemished || !eatenAsOrdinary

theorem textualCase (e : Bool) :
    ((words.drop 9).take 5 = ["אילימא", "בתמימין", "שלל", "שמים", "הוא"]) ∧
    (heavens true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 28).take 6 = ["יצאו", "אלו", "שאין", "נאכלין", "בתורת", "בהמתך"]) ∧
    (heavens false e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SpoilOfHeaven
