import VerifiedTalmud.Catalog
/-! 113a:5–8. Exactly one piece is salted. Vary the unresolved treatment of two salted pieces. Compare two readings that agree on both asymmetric clauses. Treat neither as a final ruling. -/
namespace Talmud.ContrastingSaltedAndUnsaltedPieces
open Catalog

def paragraph5 : List String := ["ה\"נ", "מסתברא", "דאי", "סלקא", "דעתך", "רישא", "שניהם", "מלוחים", "השתא", "שניהם", "מלוחים", "שרי", "טהור", "מליח", "וטמא", "תפל", "מיבעיא"]
def paragraph6 : List String := ["אי", "משום", "הא", "לא", "איריא", "תנא", "סיפא", "לגלויי", "רישא", "דלא", "תימא", "רישא", "טהור", "מליח", "וטמא", "תפל", "אבל", "שניהם", "מלוחין", "אסור", "תנא", "סיפא", "טהור", "מליח", "וטמא", "תפל", "מכלל", "דרישא", "שניהן", "מלוחין", "ואפ\"ה", "שרי"]
def paragraph7 : List String := ["ת\"ש", "מסיפא", "דסיפא", "אבל", "אם", "היה", "טמא", "מליח", "וטהור", "תפל", "אסור", "טמא", "מליח", "וטהור", "תפל", "הוא", "דאסור", "הא", "שניהן", "מלוחין", "שרי"]
def paragraph8 : List String := ["איידי", "דתנא", "רישא", "טהור", "מליח", "וטמא", "תפל", "תנא", "נמי", "סיפא", "טמא", "מליח", "וטהור", "תפל"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev permittedPair (cleanSalt uncleanSalt bothAllowed : Bool) := !uncleanSalt || (cleanSalt && bothAllowed)

theorem textualCase (c b : Bool) :
    ((words.drop 12).take 4 = ["טהור", "מליח", "וטמא", "תפל"] ∧
     (words.drop 52).take 8 = ["אבל", "אם", "היה", "טמא", "מליח", "וטהור", "תפל", "אסור"]) ∧
    (permittedPair c (!c) b = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence (c u : Bool) :
    ((words.drop 66).take 4 = ["הא", "שניהן", "מלוחין", "שרי"] ∧
     (words.drop 70).take 7 = ["איידי", "דתנא", "רישא", "טהור", "מליח", "וטמא", "תפל"]) ∧
    (permittedPair c u true ≠ permittedPair c u false ↔ c = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases u <;> decide

end Talmud.ContrastingSaltedAndUnsaltedPieces
