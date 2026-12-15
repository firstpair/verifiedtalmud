import VerifiedTalmud.Catalog
/-! 9a:4–5. In the absence of independent evidence, model each party’s own assertion as binding that party. Compare the suggested distinction with accepting the claim even where the claimant’s expertise is doubtful. -/
namespace Talmud.AsymmetricClaimsOfBetrothal
open Catalog

def paragraph4 : List String := ["מאי", "קמ\"ל", "תנינא", "האומר", "לאשה", "קדשתיך", "והיא", "אומרת", "לא", "קדשתני", "היא", "מותרת", "בקרוביו", "והוא", "אסור", "בקרובותיה"]
def paragraph5 : List String := ["מהו", "דתימא", "התם", "דודאי", "קים", "ליה", "אבל", "הכא", "מיקם", "הוא", "דלא", "קים", "ליה", "קמ\"ל"]

def words : List String := paragraph4 ++ paragraph5
abbrev boundByClaim (claims certainRequired certain : Bool) := claims && (!certainRequired || certain)

theorem textualCase  :
    ((words.drop 3).take 7 = ["האומר", "לאשה", "קדשתיך", "והיא", "אומרת", "לא", "קדשתני"] ∧
     (words.drop 10).take 6 = ["היא", "מותרת", "בקרוביו", "והוא", "אסור", "בקרובותיה"]) ∧
    (boundByClaim true false true = true ∧ boundByClaim false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 18).take 12 = ["התם", "דודאי", "קים", "ליה", "אבל", "הכא", "מיקם", "הוא", "דלא", "קים", "ליה", "קמ\"ל"]) ∧
    (boundByClaim true true c ≠ boundByClaim true false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AsymmetricClaimsOfBetrothal
