import VerifiedTalmud.Catalog
/-! 65a:21–22. Use the two sizes of creatures in the aligned explanation. Select exactly one class. Record the judgment in this example without generalizing beyond the charm discussed. -/
namespace Talmud.AbayesApplicationOfTheCharmerRule
open Catalog

def paragraph21 : List String := ["ת\"ר", "(דברים", "יח,", "יא)", "חובר", "חבר", "אחד", "חבר", "גדול", "ואחד", "חבר", "קטן", "ואפי'", "נחשים", "ועקרבים"]
def paragraph22 : List String := ["אמר", "אביי", "הלכך", "האי", "מאן", "דצמיד", "זיבורא", "ועקרבא", "אע\"ג", "דקא", "מיכוין", "דלא", "ליזקו", "אסור"]

def words : List String := paragraph21 ++ paragraph22
abbrev covered (large small : Bool) := large || small
abbrev application := «abaye»

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 16).take 1 = ["אביי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 9 = ["אחד", "חבר", "גדול", "ואחד", "חבר", "קטן", "ואפי'", "נחשים", "ועקרבים"]) ∧
    (covered l (!l) = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 15).take 2 = ["אמר", "אביי"] ∧
     (words.drop 23).take 6 = ["אע\"ג", "דקא", "מיכוין", "דלא", "ליזקו", "אסור"]) ∧
    (application = «abaye» ∧ covered false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayesApplicationOfTheCharmerRule
