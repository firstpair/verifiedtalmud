import VerifiedTalmud.Catalog
/-! 70a:17–18. The consecutive two-word expressions are identical in the initial quotations for Passover and teruma. The argument requires the phrase to be available for the analogy to resist the stated objection. The reply affirms availability. -/
namespace Talmud.TheSharedSojournerPhrase
open Catalog

def paragraph17 : List String := ["אמר", "מר", "ר\"א", "אומר", "נאמר", "תושב", "ושכיר", "בפסח", "ונאמר", "תושב", "ושכיר", "בתרומה", "מה", "תושב", "ושכיר", "האמור", "בפסח", "ערל", "אסור", "בו", "אף", "תושב", "ושכיר", "האמור", "בתרומה", "ערל", "אסור", "בו"]
def paragraph18 : List String := ["מופנה", "דאי", "לאו", "מופנה", "איכא", "למיפרך", "מה", "לפסח", "שכן", "חייבין", "עליו", "משום", "פיגול", "ונותר", "וטמא", "לאיי", "אפנויי", "מופנה"]

def words : List String := paragraph17 ++ paragraph18
abbrev transfers (matching available : Bool) := matching && available

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 8 = ["נאמר", "תושב", "ושכיר", "בפסח", "ונאמר", "תושב", "ושכיר", "בתרומה"]) ∧
    ((paragraph17.drop 5).take 2 = (paragraph17.drop 9).take 2 ∧ (paragraph17.drop 5).take 2 = ["תושב","ושכיר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 28).take 6 = ["מופנה", "דאי", "לאו", "מופנה", "איכא", "למיפרך"] ∧
     (words.drop 43).take 3 = ["לאיי", "אפנויי", "מופנה"]) ∧
    (transfers true a = a ∧ transfers true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheSharedSojournerPhrase
