import VerifiedTalmud.Catalog
/-! 81a:5. Rav Naḥman distinguishes a shared category from the effect on appetite. The first test accepts and the second rejects precisely when the classification is shared without the required effect. The two proposed grounds give equal results exactly when common classification and the required effect coincide. -/
namespace Talmud.NachmanTwoCombinationTests
open Catalog

def words : List String := ["רב", "נחמן", "אמר", "אפילו", "תימא", "רבנן", "עד", "כאן", "לא", "קא", "אמרי", "רבנן", "התם", "אלא", "לענין", "טומאה", "דשם", "טומאה", "חד", "היא", "אבל", "הכא", "משום", "יתובי", "דעתא", "הוא", "והאי", "לא", "מיתבא", "דעתיה"]

def combine (purity sameClass settles : Bool) := if purity then sameClass else settles

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (c e : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 13).take 7 = ["אלא", "לענין", "טומאה", "דשם", "טומאה", "חד", "היא"] ∧
     (words.drop 20).take 10 = ["אבל", "הכא", "משום", "יתובי", "דעתא", "הוא", "והאי", "לא", "מיתבא", "דעתיה"]) ∧
    ((combine true c e = true ∧ combine false c e = false) ↔ c = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

theorem consequence (c e : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 10 = ["עד", "כאן", "לא", "קא", "אמרי", "רבנן", "התם", "אלא", "לענין", "טומאה"] ∧
     (words.drop 20).take 6 = ["אבל", "הכא", "משום", "יתובי", "דעתא", "הוא"]) ∧
    (combine true c e = combine false c e ↔ c = e) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.NachmanTwoCombinationTests
