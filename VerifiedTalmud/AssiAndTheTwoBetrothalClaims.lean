import VerifiedTalmud.Catalog
/-! 63b:8–9. Model the concern about collusion as specific to the woman’s own unidentified betrothal report. The identity of the first speaker changes the decision on the claimant precisely if this concern is active. Keep the restriction on a later challenger conditional on an accepted first claim and completed marriage. Under the father’s report the condition depends only on completion, regardless of the separate collusion concern. -/
namespace Talmud.AssiAndTheTwoBetrothalClaims
open Catalog

def paragraph8 : List String := ["תניא", "כוותיה", "דרב", "אסי", "קידשתי", "את", "בתי", "ואיני", "יודע", "למי", "קידשתיה", "ובא", "אחד", "ואמר", "קידשתיה", "אף", "נאמן", "לכנוס", "כנסה", "ובא", "אחר", "ואמר", "אני", "קדשתיה", "לא", "כל", "הימנו", "לאוסרה", "עליו"]
def paragraph9 : List String := ["האשה", "שאמרה", "נתקדשתי", "ואיני", "יודעת", "למי", "נתקדשתי", "ובא", "אחד", "ואמר", "אני", "קידשתי", "אין", "נאמן", "לכנוס", "מפני", "שהיא", "מחפה", "עליו"]

def words : List String := paragraph8 ++ paragraph9
def credited (father risk : Bool) := father || !risk

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 2).take 2 = ["דרב", "אסי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 4).take 7 = ["קידשתי", "את", "בתי", "ואיני", "יודע", "למי", "קידשתיה"] ∧
     (words.drop 15).take 3 = ["אף", "נאמן", "לכנוס"] ∧
     (words.drop 29).take 3 = ["האשה", "שאמרה", "נתקדשתי"] ∧
     (words.drop 41).take 7 = ["אין", "נאמן", "לכנוס", "מפני", "שהיא", "מחפה", "עליו"]) ∧
    (credited true r ≠ credited false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r married : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 18).take 11 = ["כנסה", "ובא", "אחר", "ואמר", "אני", "קדשתיה", "לא", "כל", "הימנו", "לאוסרה", "עליו"] ∧
     (words.drop 15).take 3 = ["אף", "נאמן", "לכנוס"]) ∧
    ((credited true r && married) = true ↔ married = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases married <;> decide

end Talmud.AssiAndTheTwoBetrothalClaims
