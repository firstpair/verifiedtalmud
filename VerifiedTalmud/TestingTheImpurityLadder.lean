import VerifiedTalmud.Catalog
/-! 19a:2–3. Start with Akiva’s third degree for ordinary food and apply the proposed successive increments for teruma and consecrated food. This is the hypothetical prediction. No starting degree of at least three permits that ceiling with both increments. The question whether Akiva himself accepts Yosei’s inference remains open here. -/
namespace Talmud.TestingTheImpurityLadder
open Catalog

def paragraph2 : List String := ["ואי", "ס\"ד", "סבר", "כר\"ע", "ניתני", "נמי", "רביעי", "בתרומה", "וחמישי", "בקודש"]
def paragraph3 : List String := ["אלא", "ר\"ע", "לא", "סבר", "כר'", "יוסי", "מנלן"]

def words : List String := paragraph2 ++ paragraph3
abbrev levels (ordinary : Nat) := (ordinary+1,ordinary+2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 11).take 1 = ["ר\"ע"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 14).take 2 = ["כר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 6 = ["ניתני", "נמי", "רביעי", "בתרומה", "וחמישי", "בקודש"]) ∧
    (levels 3 = (4,5)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 7 = ["אלא", "ר\"ע", "לא", "סבר", "כר'", "יוסי", "מנלן"]) ∧
    (3 ≤ n → 4 < (levels n).2) := by
  refine ⟨by decide, ?_⟩
  simp [levels] ; omega

end Talmud.TestingTheImpurityLadder
