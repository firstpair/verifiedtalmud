import VerifiedTalmud.Catalog
/-! 45b:22–24. One depends on a measure and the other on whether the owner minds. The Mishnah says “and likewise,” which cannot be read as “not so.” -/
namespace Talmud.LikewiseForImpurity
open Catalog

def paragraph22 : List String := ["מי", "דמי", "התם", "בשיעורא", "תליא", "מילתא", "הכא", "בקפידא", "תליא", "מילתא"]
def paragraph23 : List String := ["אמר", "רב", "יהודה", "אימא", "ולענין", "הטומאה", "אינו", "כן"]
def paragraph24 : List String := ["א\"ל", "אביי", "הא", "וכן", "לענין", "טומאה", "קתני", "אלא", "אמר", "אביי", "הכי", "קאמר", "וכן"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev alike (first second : Bool) := first == second
abbrev readingFits (saysLikewise emendedToNot : Bool) := !(saysLikewise && emendedToNot)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 11).take 2 = ["רב", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 19).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 8 = ["התם", "בשיעורא", "תליא", "מילתא", "הכא", "בקפידא", "תליא", "מילתא"]) ∧
    (alike true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 20).take 5 = ["הא", "וכן", "לענין", "טומאה", "קתני"]) ∧
    (readingFits true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.LikewiseForImpurity
