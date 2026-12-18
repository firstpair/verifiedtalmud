import VerifiedTalmud.Catalog
/-! 58b:21–22. The first flag selects Rabbi Elazar’s view; the others say whether the hand was cut off and whether the man was buried. For Rabbi Elazar only burial ends the danger, citing Job 22:8. -/
namespace Talmud.StrikingHandAndBurial
open Catalog

def paragraph21 : List String := ["רב", "הונא", "אמר", "תיקצץ", "ידו", "שנאמר", "(איוב", "לח,", "טו)", "וזרוע", "רמה", "תשבר", "רב", "הונא", "קץ", "ידא"]
def paragraph22 : List String := ["ר\"א", "אומר", "אין", "לו", "תקנה", "אלא", "קבורה:", "שנאמר", "(איוב", "כב,", "ח)", "ואיש", "זרוע", "לו", "הארץ"]

def words : List String := paragraph21 ++ paragraph22
abbrev remedied2348 (elazar handCut buried : Bool) : Bool := if elazar then buried else handCut || buried

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 5 = ["רב", "הונא", "אמר", "תיקצץ", "ידו"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 16).take 5 = ["ר\"א", "אומר", "אין", "לו", "תקנה"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 5 = ["רב", "הונא", "אמר", "תיקצץ", "ידו"]) ∧
    (remedied2348 false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 16).take 7 = ["ר\"א", "אומר", "אין", "לו", "תקנה", "אלא", "קבורה:"]) ∧
    (remedied2348 true true false = false ∧ remedied2348 true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StrikingHandAndBurial
