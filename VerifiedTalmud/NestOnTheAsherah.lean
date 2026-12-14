import VerifiedTalmud.Catalog
/-! 42b:3–5. Record the direction of the objection as the paragraph states it. The first flag marks twigs broken from the worshipped tree itself. -/
namespace Talmud.NestOnTheAsherah
open Catalog

def paragraph3 : List String := ["איתיביה", "ר'", "שמעון", "בן", "לקיש", "לר'", "יוחנן", "קן", "שבראש", "האילן", "של", "הקדש", "לא", "נהנין", "ולא", "מועלין", "בראשה", "של", "אשרה", "יתיז", "בקנה"]
def paragraph4 : List String := ["קס\"ד", "כגון", "ששברה", "ממנו", "עצים", "וקינתה", "בהן", "וקתני", "יתיז", "בקנה"]
def paragraph5 : List String := ["הב\"ע", "כגון", "דאייתי", "עצים", "מעלמא", "וקינתה", "בהן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev objectionTo (p : Person) : Option Person := if p = «rabbi-shimon-b-lakish» then some «rabbi-yochanan-b-napacha» else none
abbrev nestForbidden (fromTheTree stillIdolatrous : Bool) := fromTheTree && stillIdolatrous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 5 = ["קן", "שבראש", "האילן", "של", "הקדש"]) ∧
    (objectionTo «rabbi-shimon-b-lakish» = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 5 = ["דאייתי", "עצים", "מעלמא", "וקינתה", "בהן"]) ∧
    (nestForbidden false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NestOnTheAsherah
