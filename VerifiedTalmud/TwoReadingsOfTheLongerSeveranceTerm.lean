import VerifiedTalmud.Catalog
/-! 21b:8–9. The aligned exchange identifies the first other as Rabbi Yosei HaGelili. Code writing as true and complete severance as false. Count only lessons from the scroll phrase and its expanded form. The Rabbis retain the basic lesson of severance from the preceding discussion. Compare only how many lessons the phrase supplies, without assigning their basic lesson to writing. -/
namespace Talmud.TwoReadingsOfTheLongerSeveranceTerm
open Catalog

def paragraph8 : List String := ["ואידך", "מכרת", "כריתות"]
def paragraph9 : List String := ["ואידך", "כרת", "כריתות", "לא", "דרשי:"]

def words : List String := paragraph8 ++ paragraph9
abbrev grounds1570 (expansion : Bool) := if expansion then [true,false] else [false]
def inPassage (p : Person) : Bool := [«rabbi-yose-hagelili»].contains p

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 3 = ["ואידך", "מכרת", "כריתות"] ∧
     (words.drop 3).take 5 = ["ואידך", "כרת", "כריתות", "לא", "דרשי:"]) ∧
    ((grounds1570 e).length = 2 ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 3).take 5 = ["ואידך", "כרת", "כריתות", "לא", "דרשי:"]) ∧
    ((grounds1570 false).length + 1 = (grounds1570 true).length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfTheLongerSeveranceTerm
