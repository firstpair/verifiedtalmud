import VerifiedTalmud.Catalog
/-! 3a:13–14. The witnesses said thirty days; the borrower says ten years, taken as 3650 days. The gap between the terms is what the court must value. The first flag marks witnesses proven conspiring, the second a loan with a stated term. The court assesses what a person would give to hold a thousand zuz for ten years rather than thirty days, and they pay that difference. -/
namespace Talmud.ThousandZuzDueInThirtyDays
open Catalog

def paragraph13 : List String := ["מתני׳", "מעידין", "אנו", "באיש", "פלוני", "שהוא", "חייב", "לחבירו", "אלף", "זוז", "על", "מנת", "ליתנן", "לו", "מכאן", "ועד", "שלשים", "יום", "והוא", "אומר", "מכאן", "ועד", "עשר", "שנים"]
def paragraph14 : List String := ["אומדים", "כמה", "אדם", "רוצה", "ליתן", "ויהיו", "בידו", "אלף", "זוז", "בין", "נותנן", "מכאן", "ועד", "ל'", "יום", "בין", "נותנן", "מכאן", "ועד", "עשר", "שנים:"]

def words : List String := paragraph13 ++ paragraph14
abbrev loanGap (claimedDays actualDays : Nat) : Nat := actualDays - claimedDays
abbrev assessed (conspiring hasTerm : Bool) : Bool := conspiring && hasTerm

theorem textualCase (d : Nat) :
    ((words.drop 10).take 8 = ["על", "מנת", "ליתנן", "לו", "מכאן", "ועד", "שלשים", "יום"]) ∧
    (loanGap 30 3650 = 3620 ∧ loanGap 30 (30 + d) = d) := by
  refine ⟨by decide, ?_⟩
  unfold loanGap
  omega

theorem consequence (h : Bool) :
    ((words.drop 24).take 9 = ["אומדים", "כמה", "אדם", "רוצה", "ליתן", "ויהיו", "בידו", "אלף", "זוז"]) ∧
    (assessed true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ThousandZuzDueInThirtyDays
