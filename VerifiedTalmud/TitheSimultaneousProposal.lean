import VerifiedTalmud.Catalog
/-! 60b:11–13. Compare the proposed exception for simultaneous designations with the challenge that the general rule includes them. Fix the eleventh as called tenth. For sequential exit, both readings exclude the eleventh if silence preserves the tenth designation. The answer uses silence to explain the general clause. -/
namespace Talmud.TitheSimultaneousProposal
open Catalog

def paragraph11 : List String := ["יתיב", "רב", "כהנא", "וקאמר", "ליה", "להא", "שמעתא", "אמר", "ליה", "רב", "אשי", "לרב", "כהנא", "והלא", "לא", "נעקר", "שם", "עשירי", "הימנו", "ותנן", "זה", "הכלל", "כל", "זמן", "שלא", "נעקר", "שם", "עשירי", "הימנו", "אין", "אחד", "עשר", "מקודש", "הני", "מילי", "בזה", "אחר", "זה", "אבל", "בבת", "אחת", "תרוייהו", "קא", "קדשי"]
def paragraph12 : List String := ["בזה", "אחר", "זה", "בהדיא", "קתני", "לה", "קרא", "לתשיעי", "עשירי", "ולעשירי", "עשירי", "ולאחד", "עשר", "עשירי", "אין", "אחד", "עשר", "מקודש", "זה", "הכלל", "לאיתויי", "מאי", "לאו", "לאיתויי", "בבת", "אחת"]
def paragraph13 : List String := ["לא", "לאיתויי", "יצא", "עשירי", "ולא", "דבר", "דהא", "לא", "נעקר", "שם", "עשירי", "הימנו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
def proposal (together displaced : Bool) := together || displaced
def broad (displaced : Bool) := displaced

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 9).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (t d : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 35).take 3 = ["בזה", "אחר", "זה"] ∧
     (words.drop 38).take 6 = ["אבל", "בבת", "אחת", "תרוייהו", "קא", "קדשי"] ∧
     (words.drop 66).take 4 = ["לאו", "לאיתויי", "בבת", "אחת"]) ∧
    (proposal t d ≠ broad d ↔ t = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 72).take 4 = ["יצא", "עשירי", "ולא", "דבר"] ∧
     (words.drop 76).take 6 = ["דהא", "לא", "נעקר", "שם", "עשירי", "הימנו"]) ∧
    ((proposal false d = false ∧ broad d = false) ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TitheSimultaneousProposal
