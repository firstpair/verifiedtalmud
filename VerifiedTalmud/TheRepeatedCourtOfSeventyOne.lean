import VerifiedTalmud.Catalog
/-! 20b:4–5. The first of three royal prerogatives is conditioned on a decision of the court of seventy-one. The other topics concern the road and priority in distribution. It is included again to collect royal matters together. A previously taught requirement joins two further topics in this mishna. -/
namespace Talmud.TheRepeatedCourtOfSeventyOne
open Catalog

def paragraph4 : List String := ["מתני׳", "ומוציא", "למלחמת", "הרשות", "על", "פי", "בית", "דין", "של", "שבעים", "ואחד", "ופורץ", "לעשות", "לו", "דרך", "ואין", "ממחה", "בידו", "דרך", "המלך", "אין", "לו", "שיעור", "וכל", "העם", "בוזזין", "ונותנין", "לו", "והוא", "נוטל", "חלק", "בראש:"]
def paragraph5 : List String := ["גמ׳", "תנינא", "חדא", "זימנא", "אין", "מוציאין", "למלחמת", "הרשות", "אלא", "ע\"פ", "ב\"ד", "של", "שבעים", "ואחד", "איידי", "דתנא", "כל", "מילי", "דמלך", "תנא", "נמי", "מוציאין", "למלחמת", "הרשות"]

def words : List String := paragraph4 ++ paragraph5
abbrev mandate456 (judges : Nat) (approval : Bool) := judges = 71 ∧ approval = true
abbrev headings456 := ["court","road","first share"]

theorem textualCase (a : Bool) :
    ((words.drop 1).take 10 = ["ומוציא", "למלחמת", "הרשות", "על", "פי", "בית", "דין", "של", "שבעים", "ואחד"] ∧
     (words.drop 18).take 5 = ["דרך", "המלך", "אין", "לו", "שיעור"] ∧
     (words.drop 28).take 4 = ["והוא", "נוטל", "חלק", "בראש:"]) ∧
    (mandate456 71 a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 33).take 3 = ["תנינא", "חדא", "זימנא"] ∧
     (words.drop 46).take 10 = ["איידי", "דתנא", "כל", "מילי", "דמלך", "תנא", "נמי", "מוציאין", "למלחמת", "הרשות"]) ∧
    (headings456.head? = some "court" ∧ headings456.tail = ["road","first share"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRepeatedCourtOfSeventyOne
