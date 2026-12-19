import VerifiedTalmud.Catalog
/-! 23a:6–7. Perhaps. Wine. -/
namespace Talmud.WageFromNazirite
open Catalog

def paragraph6 : List String := ["ודלמא", "דבילה", "קעילית", "דתניא", "אכל", "דבילה", "קעילית", "ושתה", "דבש", "וחלב", "ונכנס", "למקדש", "ועבד", "חייב"]
def paragraph7 : List String := ["אלא", "גמר", "שכר", "שכר", "מנזיר", "מה", "להלן", "יין", "אף", "כאן", "יין"]

def words : List String := paragraph6 ++ paragraph7
abbrev wine4794 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ודלמא", "דבילה", "קעילית"]) ∧
    (wine4794 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 6 = ["מה", "להלן", "יין", "אף", "כאן", "יין"]) ∧
    (wine4794 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WageFromNazirite
