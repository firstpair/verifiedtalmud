import VerifiedTalmud.Catalog
/-! 70b:14. A true flag denotes the verse about Israel and a false flag the verse about converts, as Rabba bar Rav Huna contrasts them. Only the order of the two clauses is modeled. -/
namespace Talmud.OrderOfCovenantClauses
open Catalog

def words : List String := ["[והמה]", "יהיו", "לי", "לעם", "אמר", "רבה", "בר", "רב", "הונא", "זו", "מעלה", "יתירה", "יש", "בין", "ישראל", "לגרים", "דאילו", "בישראל", "כתיב", "בהו", "(יחזקאל", "לז,", "כז)", "והייתי", "להם", "לאלהים", "[והמה]", "יהיו", "לי", "לעם", "ואילו", "בגרים", "כתיב", "(ירמיהו", "ל,", "כא)", "מי", "הוא", "זה", "ערב", "את", "לבו", "לגשת", "אלי", "נאם", "ה'", "והייתם", "לי", "לעם", "ואנכי", "אהיה", "לכם", "לאלהים"]

abbrev godFirst (israel : Bool) := israel

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 5).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 23).take 3 = ["והייתי", "להם", "לאלהים"]) ∧
    (godFirst i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 46).take 7 = ["והייתם", "לי", "לעם", "ואנכי", "אהיה", "לכם", "לאלהים"]) ∧
    (godFirst a ≠ godFirst b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OrderOfCovenantClauses
