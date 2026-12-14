import VerifiedTalmud.Catalog
/-! 37b:8–9. The first flag marks a verse of the passage, the second that it refers to an adulterer. Every verse in the passage does. The flags mark a child born of a forbidden union and his going over to idolatry. When both hold, the curse falls on his parents, who caused it. -/
namespace Talmud.BlessingsAndCursesForAdulterers
open Catalog

def paragraph8 : List String := ["דרש", "רבי", "יהודה", "בן", "נחמני", "מתורגמניה", "דרבי", "שמעון", "בן", "לקיש", "כל", "הפרשה", "כולה", "לא", "נאמרה", "אלא", "בנואף", "ונואפת"]
def paragraph9 : List String := ["(דברים", "כז,", "טו)", "ארור", "האיש", "אשר", "יעשה", "פסל", "ומסכה", "וגו'", "בארור", "סגי", "ליה", "אלא", "זה", "הבא", "על", "הערוה", "והוליד", "בן", "והלך", "לבין", "עובדי", "כוכבים", "ועבד", "עבודת", "כוכבים", "ארורין", "אביו", "ואמו", "של", "זה", "שכך", "גרמו", "לו"]

def words : List String := paragraph8 ++ paragraph9
abbrev covered (inPassage aboutAdulterer : Bool) := !inPassage || aboutAdulterer
abbrev cursedParents (fatheredMamzer sonIdolater : Bool) := fatheredMamzer && sonIdolater

def inPassage (p : Person) : Bool :=
  if p = «jehudah-b-nahman» then decide ((words.drop 0).take 5 = ["דרש", "רבי", "יהודה", "בן", "נחמני"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 4 = ["דרבי", "שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «jehudah-b-nahman» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 8 = ["כל", "הפרשה", "כולה", "לא", "נאמרה", "אלא", "בנואף", "ונואפת"]) ∧
    (covered true true = true ∧ covered true false = false ∧ covered false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «jehudah-b-nahman» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 45).take 8 = ["ארורין", "אביו", "ואמו", "של", "זה", "שכך", "גרמו", "לו"]) ∧
    (cursedParents true true = true ∧ cursedParents false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BlessingsAndCursesForAdulterers
