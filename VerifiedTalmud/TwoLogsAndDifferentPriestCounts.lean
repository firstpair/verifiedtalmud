import VerifiedTalmud.Catalog
/-! 89b:17–18. Represent each arrangement as the number of logs followed by the number of priests. His answer treats one ruling as illustrative. Both cases retain two logs and the afternoon has one additional priest. -/
namespace Talmud.TwoLogsAndDifferentPriestCounts
open Catalog

def paragraph17 : List String := ["ותמיד", "של", "שחר", "ששחטו", "שלא", "לשמו", "יהא", "טעון", "שני", "גזירין", "בכהן", "אחד", "שאם", "אי", "אתה", "אומר", "כן", "פסלתו", "ותמיד", "של", "בין", "הערבים", "ששחטו", "שלא", "לשמו", "יהא", "טעון", "שני", "גזירין", "בשני", "כהנים", "שאם", "אי", "אתה", "אומר", "כן", "פסלתו"]
def paragraph18 : List String := ["אין", "הכי", "נמי", "אלא", "אמר", "אביי", "חדא", "מינייהו", "נקט"]

def words : List String := paragraph17 ++ paragraph18
abbrev arrangement (morning : Bool) : Nat × Nat := (2, if morning then 1 else 2)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 42).take 1 = ["אביי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 12 = ["ותמיד", "של", "שחר", "ששחטו", "שלא", "לשמו", "יהא", "טעון", "שני", "גזירין", "בכהן", "אחד"] ∧
     (words.drop 18).take 13 = ["ותמיד", "של", "בין", "הערבים", "ששחטו", "שלא", "לשמו", "יהא", "טעון", "שני", "גזירין", "בשני", "כהנים"]) ∧
    ((arrangement m).1 = 2 ∧ ((arrangement m).2 = 1 ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 37).take 9 = ["אין", "הכי", "נמי", "אלא", "אמר", "אביי", "חדא", "מינייהו", "נקט"]) ∧
    ((arrangement true).1 = (arrangement false).1 ∧ (arrangement true).2 + 1 = (arrangement false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoLogsAndDifferentPriestCounts
