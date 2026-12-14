import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 98b:4–5. The two flags are the two ways of viewing an agent told to sell a half-kor who sold a kor. The host said one piece and the guests took three. Ravina, in whose name he speaks, is not identified among his namesakes. -/
namespace Talmud.AgentWhoAddsToHisInstructions
open Catalog

def paragraph4 : List String := ["איבעיא", "להו", "אמר", "ליה", "זבין", "לי", "ליתכא", "ואזל", "וזבין", "ליה", "כורא", "מאי", "מוסיף", "על", "דבריו", "הוא", "וליתכא", "מיהא", "קני", "או", "דלמא", "מעביר", "על", "דבריו", "הוא", "וליתכא", "נמי", "לא", "קני"]
def paragraph5 : List String := ["אמר", "רב", "יעקב", "מנהר", "פקוד", "משמיה", "דרבינא", "ת\"ש", "אמר", "בעה\"ב", "לשלוחו", "תן", "להן", "חתיכה", "לאורחין", "והוא", "אומר", "טלו", "שתים", "והן", "נטלו", "שלש", "כולן", "מעלו"]

def words : List String := paragraph4 ++ paragraph5
abbrev acquiresHalf (addsToWords disregardsWords : Bool) := addsToWords && !disregardsWords

def inPassage (p : Person) : Bool :=
  if p = «rav-yaakov-of-nehar-pekod» then decide ((words.drop 31).take 3 = ["יעקב", "מנהר", "פקוד"]) else
  false

theorem textualCase (a d : Bool) :
    (inPassage «rav-yaakov-of-nehar-pekod» = true ∧
     (words.drop 12).take 7 = ["מוסיף", "על", "דבריו", "הוא", "וליתכא", "מיהא", "קני"]) ∧
    (acquiresHalf a d = true ↔ (a = true ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence (host taken : Nat) :
    (inPassage «rav-yaakov-of-nehar-pekod» = true ∧
     (words.drop 40).take 11 = ["תן", "להן", "חתיכה", "לאורחין", "והוא", "אומר", "טלו", "שתים", "והן", "נטלו", "שלש"]) ∧
    (host = 1 → taken = 3 → taken - host = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AgentWhoAddsToHisInstructions
