import VerifiedTalmud.Catalog
/-! 19a:1. The first flag marks fruit that has entered the Temple, the second an eater who is not a priest. The part outside is like non-sacred produce and the part inside like consecrated property, so a non-priest is liable only for the part inside. -/
namespace Talmud.FirstFruitsInsideAndOutside
open Catalog

def words : List String := ["מאימתי", "מחייבין", "עליהן", "משיראו", "פני", "הבית", "כמאן", "כי", "האי", "תנא", "דתניא", "רבי", "אליעזר", "אומר", "בכורים", "מקצתן", "בחוץ", "ומקצתן", "בפנים", "שבחוץ", "הרי", "הן", "כחולין", "לכל", "דבריהם", "שבפנים", "הרי", "הן", "כהקדש", "לכל", "דבריהם"]

abbrev liable (inside nonPriest : Bool) := inside && nonPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 3 = ["משיראו", "פני", "הבית"]) ∧
    (liable true true = true ∧ liable false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 6 = ["שבחוץ", "הרי", "הן", "כחולין", "לכל", "דבריהם"] ∧
     (words.drop 25).take 6 = ["שבפנים", "הרי", "הן", "כהקדש", "לכל", "דבריהם"]) ∧
    (liable i true = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.FirstFruitsInsideAndOutside
