import VerifiedTalmud.Catalog
/-! 7a:15–16. Apply Rabban Shimon ben Gamliel’s division to a divisible value of twice n. Assume whole units with no remainder or valuation adjustment. This is a constraint on the arithmetic model. -/
namespace Talmud.JointDocumentClaims
open Catalog

def paragraph15 : List String := ["ת\"ר", "שנים", "אדוקין", "בשטר", "מלוה", "אומר", "שלי", "הוא", "ונפל", "ממני", "ומצאתיו", "ולוה", "אמר", "שלך", "הוא", "ופרעתיו", "לך", "יתקיים", "השטר", "בחותמיו", "דברי", "רבי"]
def paragraph16 : List String := ["רשב\"ג", "אומר", "יחלוקו"]

def words : List String := paragraph15 ++ paragraph16


def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 22).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (a b n : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 1).take 3 = ["שנים", "אדוקין", "בשטר"] ∧
     (words.drop 22).take 3 = ["רשב\"ג", "אומר", "יחלוקו"]) ∧
    (a+b = 2*n → a = b → a = n ∧ b = n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b n : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 4).take 4 = ["מלוה", "אומר", "שלי", "הוא"] ∧
     (words.drop 11).take 6 = ["ולוה", "אמר", "שלך", "הוא", "ופרעתיו", "לך"]) ∧
    (a+b = 2*n+1 → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.JointDocumentClaims
