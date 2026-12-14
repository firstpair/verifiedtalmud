import VerifiedTalmud.Catalog
/-! 6a:12–13. If the three days included the festival itself, only two would precede it. Rav Ashi argues from the wording “before their festivals”. Three days before the festival and the festival itself. -/
namespace Talmud.ThreeDaysWithoutTheFestival
open Catalog

def paragraph12 : List String := ["אמר", "רב", "אשי", "ת\"ש", "לפני", "אידיהן", "של", "עובדי", "כוכבים", "שלשה", "ימים", "ואי", "ס\"ד", "הן", "ואידיהן", "ליתני", "אידיהן", "של", "עובדי", "כוכבים", "שלשה", "ימים"]
def paragraph13 : List String := ["וכי", "תימא", "האי", "דקתני", "לפני", "אידיהן", "למעוטי", "לאחר", "אידיהן", "ליתני", "אידם", "של", "עובדי", "כוכבים", "ג'", "ימים", "לפניהם", "אלא", "ש\"מ", "הן", "בלא", "אידיהן", "ש\"מ"]

def words : List String := paragraph12 ++ paragraph13
abbrev daysBefore (festivalIncluded : Bool) : Nat := if festivalIncluded then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 7 = ["לפני", "אידיהן", "של", "עובדי", "כוכבים", "שלשה", "ימים"]) ∧
    (daysBefore false = 3 ∧ daysBefore true + 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b f : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 41).take 3 = ["הן", "בלא", "אידיהן"]) ∧
    (b = 3 → f = 1 → b + f = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeDaysWithoutTheFestival
