import VerifiedTalmud.Catalog
/-! 102a:1–2. The first flag marks a priest, the second a relative of the afflicted. Aaron was a priest but her brother; Moses, in the midrash, was not a priest. The Holy One therefore quarantined her Himself. The first flag marks a non-priest, the second inspection of marks. The midrash calls Moses a non-priest, which the Gemara sets against the view that he served as priest. -/
namespace Talmud.MiriamQuarantinedByTheHolyOne
open Catalog

def paragraph1 : List String := ["ואין", "זר", "רואה", "את", "הנגעים", "וא\"ת", "אהרן", "הסגירה", "אהרן", "קרוב", "הוא", "ואין", "קרוב", "רואה", "את", "הנגעים", "אלא", "כבוד", "גדול", "חלק", "לה", "הקב\"ה", "למרים", "אותה", "שעה", "אני", "כהן", "ואני", "מסגירה", "אני", "חולטה", "ואני", "פוטרה"]
def paragraph2 : List String := ["קתני", "מיהת", "משה", "זר", "ואין", "זר", "רואה", "את", "הנגעים"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayInspect (priest relative : Bool) := priest && !relative
abbrev excluded (nonPriest inspecting : Bool) := nonPriest && inspecting

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 35).take 3 = ["משה", "זר", "ואין"]) else
  if p = «aaron» then decide ((words.drop 6).take 2 = ["אהרן", "הסגירה"]) else
  if p = «miriam» then decide ((words.drop 22).take 1 = ["למרים"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 8).take 8 = ["אהרן", "קרוב", "הוא", "ואין", "קרוב", "רואה", "את", "הנגעים"]) ∧
    (mayInspect true true = false ∧ mayInspect false r = false ∧ mayInspect true false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (i n : Bool) :
    (inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 33).take 9 = ["קתני", "מיהת", "משה", "זר", "ואין", "זר", "רואה", "את", "הנגעים"]) ∧
    (excluded true true = true ∧ excluded false i = false ∧ excluded n false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases n <;> decide

end Talmud.MiriamQuarantinedByTheHolyOne
