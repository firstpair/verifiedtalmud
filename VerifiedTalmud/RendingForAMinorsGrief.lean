import VerifiedTalmud.Catalog
/-! 14b:1–3. The flags mark rending to arouse grief and a duty of mourning. The minor’s clothes are rent to arouse grief in others, although he does not mourn. Rav Ashi says the baraita never stated it; it was only inferred, and perhaps some of those listed are forbidden a haircut and some permitted. The flags mark an inference only and that all listed are alike; an inference is conclusive only if all are alike. -/
namespace Talmud.RendingForAMinorsGrief
open Catalog

def paragraph1 : List String := ["ואי", "אמרת", "קטן", "אית", "ביה", "פלוגתא", "נמצאת", "אבילות", "נוהגת", "בקטן"]
def paragraph2 : List String := ["והתניא", "מקרעין", "לקטן", "מפני", "עגמת", "נפש"]
def paragraph3 : List String := ["אמר", "רב", "אשי", "מי", "קתני", "הא", "אסורין", "דלמא", "יש", "מהן", "אסור", "ויש", "מהן", "מותר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev rendsForMinor (forGrief mourns : Bool) : Bool := forGrief || mourns
abbrev conclusive (inferredOnly allAlike : Bool) : Bool := !inferredOnly || allAlike
abbrev responder : Person := «rav-ashi»

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 17).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 11).take 5 = ["מקרעין", "לקטן", "מפני", "עגמת", "נפש"]) ∧
    (rendsForMinor true false = true ∧ rendsForMinor false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 23).take 7 = ["דלמא", "יש", "מהן", "אסור", "ויש", "מהן", "מותר"]) ∧
    (responder = «rav-ashi» ∧ conclusive true false = false ∧ conclusive true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RendingForAMinorsGrief
