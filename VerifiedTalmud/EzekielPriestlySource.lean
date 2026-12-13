import VerifiedTalmud.Catalog
/-! 83b:19. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.EzekielPriestlySource
open Catalog

def words : List String := ["אבל", "ערל", "אונן", "יושב", "באזהרה", "ערל", "מנלן", "אמר", "רב", "חסדא", "דבר", "זה", "מתורת", "משה", "רבינו", "לא", "למדנו", "עד", "שבא", "יחזקאל", "בן", "בוזי", "ולמדנו", "(יחזקאל", "מד,", "ט)", "כל", "בן", "נכר", "ערל", "לב"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-chisda» then atWords ["רב", "חסדא"] else
  if p = «moses» then atWords ["משה", "רבינו"] else
  if p = «ezekiel» then atWords ["יחזקאל", "בן", "בוזי"] else
  []

theorem premise :
    witness «rav-chisda» = [8] ∧
    witness «moses» = [13] ∧
    witness «ezekiel» = [19] ∧
    atWords ["מתורת", "משה", "רבינו", "לא", "למדנו"] = [12] ∧
    atWords ["עד", "שבא", "יחזקאל", "בן", "בוזי", "ולמדנו"] = [17] := by decide

theorem analysis :
    witness «rav-chisda» = [8] ∧
    witness «ezekiel» = [19] ∧
    atWords ["ערל", "מנלן"] = [5] ∧
    atWords ["כל", "בן", "נכר", "ערל", "לב"] = [26] := by decide

end Talmud.EzekielPriestlySource
