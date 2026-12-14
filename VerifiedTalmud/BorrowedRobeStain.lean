import VerifiedTalmud.Catalog
/-! 58a:17–18. The first flag marks the tall woman, the second a stain at the height of the tall woman’s private parts. The short woman is impure in any case; the tall one only when the stain is at her height. The first flag marks that the lender examined the robe, the second that the question concerns ritual impurity rather than her claims at law. For impurity the borrower is impure and the lender pure. -/
namespace Talmud.BorrowedRobeStain
open Catalog

def paragraph17 : List String := ["ת\"ר", "ארוכה", "שלבשה", "חלוקה", "של", "קצרה", "וקצרה", "שלבשה", "חלוקה", "של", "ארוכה", "אם", "מגיע", "כנגד", "בית", "התורפה", "של", "ארוכה", "שתיהן", "טמאות", "ואם", "לאו", "ארוכה", "טהורה", "וקצרה", "טמאה"]
def paragraph18 : List String := ["תניא", "אידך", "בדקה", "חלוקה", "והשאילתו", "לחבירתה", "היא", "טהורה", "וחבירתה", "תולה", "בה", "אמר", "רב", "ששת", "ולענין", "דינא", "תנן", "אבל", "לענין", "טומאה", "היא", "טהורה", "וחבירתה", "טמאה"]

def words : List String := paragraph17 ++ paragraph18
abbrev impureT (tall reachesMark : Bool) := !tall || reachesMark
abbrev borrowerImpure (lenderExamined forTumah : Bool) := lenderExamined && forTumah

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 37).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 22).take 4 = ["ארוכה", "טהורה", "וקצרה", "טמאה"]) ∧
    (impureT false r = true ∧ impureT true false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 46).take 4 = ["היא", "טהורה", "וחבירתה", "טמאה"]) ∧
    (borrowerImpure true true = true ∧ borrowerImpure e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BorrowedRobeStain
