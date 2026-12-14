import VerifiedTalmud.Catalog
/-! 48a:2. Count the two who agree and the one who differs. Assume three witnesses in all. -/
namespace Talmud.OneAgainstTwo
open Catalog

def words : List String := ["מאי", "לאו", "לעדות", "ממון", "אמר", "רבא", "הוא", "ואחר", "מצטרפין", "לעדות", "אחרת", "של", "ר\"ח", "דהוי", "להו", "תרי", "וחד", "ואין", "דבריו", "של", "אחד", "במקום", "שנים:"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 4 = ["דהוי", "להו", "תרי", "וחד"]) ∧
    (a = 2 → b = 1 → b < a) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 6 = ["ואין", "דבריו", "של", "אחד", "במקום", "שנים:"]) ∧
    (a + b = 3 → b = 1 → a = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OneAgainstTwo
