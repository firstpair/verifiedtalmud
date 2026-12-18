import VerifiedTalmud.Catalog
/-! 53b:4–5. On the original reading her stain defiles consecrated items more severely than her seeing. Severity is a number. Rabbi Shimon ben Elazar does not let the stain be stricter than seeing in any respect. -/
namespace Talmud.StainNoStricterThanSeeing
open Catalog

def paragraph4 : List String := ["והא", "מצינו", "כתמה", "חמור", "מראייתה", "לענין", "קדשים"]
def paragraph5 : List String := ["אלא", "תני", "הכי", "ר\"ש", "בן", "אלעזר", "אומר", "אף", "קדשים", "אינה", "מטמאה", "שלא", "יהא", "כתמה", "חמור", "מראייתה", "לכל", "דבר"]

def words : List String := paragraph4 ++ paragraph5
abbrev seeing2357 : Nat := 1
abbrev stain2357 (revised : Bool) : Nat := if revised then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 10).take 4 = ["ר\"ש", "בן", "אלעזר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 0).take 7 = ["והא", "מצינו", "כתמה", "חמור", "מראייתה", "לענין", "קדשים"]) ∧
    (stain2357 false > seeing2357) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 18).take 7 = ["שלא", "יהא", "כתמה", "חמור", "מראייתה", "לכל", "דבר"]) ∧
    (stain2357 true ≤ seeing2357) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StainNoStricterThanSeeing
