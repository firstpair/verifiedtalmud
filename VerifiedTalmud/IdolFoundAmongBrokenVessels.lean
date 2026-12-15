import VerifiedTalmud.Catalog
/-! 13b:10–11. The first flag is Abaye’s view, the second that the buyer paid before pulling. For Rava both clauses are a mistaken purchase; they differ only in how it looks. Once he paid, he should have examined the goods before pulling, so the latter clause is not a mistaken purchase. -/
namespace Talmud.IdolFoundAmongBrokenVessels
open Catalog

def paragraph10 : List String := ["אלא", "אמר", "רבא", "רישא", "וסיפא", "מקח", "טעות", "רישא", "דלא", "יהיב", "זוזי", "לא", "מיחזי", "כעבודת", "כוכבים", "ביד", "ישראל", "סיפא", "דיהיב", "זוזי", "מיחזי", "כעבודת", "כוכבים", "ביד", "ישראל"]
def paragraph11 : List String := ["ואביי", "אמר", "לך", "רישא", "מקח", "טעות", "דלא", "ידע", "דהא", "לא", "יהיב", "ליה", "זוזי", "סיפא", "לאו", "מקח", "טעות", "הוא", "דכיון", "דיהיב", "זוזי", "כי", "קא", "משיך", "איבעי", "לעיוני", "והדר", "מימשך"]

def words : List String := paragraph10 ++ paragraph11
abbrev mistakenSale (abayeView paid : Bool) : Bool := !paid || !abayeView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 25).take 1 = ["ואביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 4 = ["רישא", "וסיפא", "מקח", "טעות"]) ∧
    (mistakenSale false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 38).take 5 = ["סיפא", "לאו", "מקח", "טעות", "הוא"]) ∧
    (mistakenSale true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.IdolFoundAmongBrokenVessels
