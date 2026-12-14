import VerifiedTalmud.Catalog
/-! 65a:7–8. Each party is bound only by his or her own claim. The count is one exactly when she does not make the claim as well. The Mishnah leaves the younger woman permitted to his relatives. The second flag is the credence a father has for his daughter, which the mother lacks. -/
namespace Talmud.MotherDaughterBetrothalClaims
open Catalog

def paragraph7 : List String := ["מתני׳", "האומר", "לאשה", "קדשתיך", "והיא", "אומרת", "לא", "קדשתני", "הוא", "אסור", "בקרובותיה", "והיא", "מותרת", "בקרוביו", "היא", "אומרת", "קדשתני", "והוא", "אומר", "לא", "קדשתיך", "הוא", "מותר", "בקרובותיה", "והיא", "אסורה", "בקרוביו"]
def paragraph8 : List String := ["קידשתיך", "והיא", "אומרת", "לא", "קידשת", "אלא", "בתי", "הוא", "אסור", "בקרובות", "גדולה", "וגדולה", "מותרת", "בקרוביו", "הוא", "מותר", "בקרובות", "קטנה", "וקטנה", "מותרת", "בקרוביו"]

def words : List String := paragraph7 ++ paragraph8
abbrev restrictedParties (heClaims sheClaims : Bool) : Nat := heClaims.toNat + sheClaims.toNat
abbrev daughterBound (motherClaims motherBelieved : Bool) := motherClaims && motherBelieved

theorem textualCase (s : Bool) :
    ((words.drop 8).take 6 = ["הוא", "אסור", "בקרובותיה", "והיא", "מותרת", "בקרוביו"]) ∧
    (restrictedParties true s = 1 ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    ((words.drop 41).take 7 = ["הוא", "מותר", "בקרובות", "קטנה", "וקטנה", "מותרת", "בקרוביו"]) ∧
    (daughterBound m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MotherDaughterBetrothalClaims
