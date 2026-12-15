import VerifiedTalmud.Catalog
/-! 50b:1–2. The communal classification would contrast with the individual classification of the Yom Kippur bull. Partners supply a distinct alternative. This counterexample leaves substitution itself undecided. -/
namespace Talmud.PartnersAsAThirdClassification
open Catalog

def paragraph1 : List String := ["לדברי", "האומר", "פר", "יום", "הכפורים", "קרבן", "יחיד", "עושה", "תמורה", "או", "אינו", "עושה", "תמורה", "לאו", "מכלל", "דאיכא", "למאן", "דאמר", "דצבור"]
def paragraph2 : List String := ["לא", "מכלל", "דאיכא", "למאן", "דאמר", "דשותפין"]

def words : List String := paragraph1 ++ paragraph2
inductive Ownership where | individual | community | partners deriving DecidableEq
abbrev alternative (o : Ownership) := o ≠ .individual

theorem textualCase  :
    ((words.drop 13).take 6 = ["לאו", "מכלל", "דאיכא", "למאן", "דאמר", "דצבור"]) ∧
    (alternative .community) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 6 = ["לא", "מכלל", "דאיכא", "למאן", "דאמר", "דשותפין"]) ∧
    (alternative .partners ∧ Ownership.partners ≠ .community) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartnersAsAThirdClassification
