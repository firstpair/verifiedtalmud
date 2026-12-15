import VerifiedTalmud.Catalog
/-! 73a:7–8. The input is the number of consecutive days of bleeding. The baraita extends the rule from three days to two (“days”) and to one (“all the days”). The first flag marks the woman (a zava), otherwise the man (a zav), the second that the discharge occurred. The verse’s “she” teaches that a zava renders her partner impure, but a zav does not render impure the one with whom he has intercourse in this way. -/
namespace Talmud.ZavaRendersHerPartnerImpure
open Catalog

def paragraph7 : List String := ["ואין", "לי", "אלא", "שלשה", "ימים", "שני", "ימים", "מנין", "ת\"ל", "ימי", "יום", "אחד", "מנין", "ת\"ל", "כל", "ימי"]
def paragraph8 : List String := ["טמאה", "מלמד", "שמטמאה", "את", "בועלה", "כנדה", "היא", "היא", "מטמאה", "את", "בועלה", "ואין", "הזב", "מטמא", "מה", "שהוא", "בועל"]

def words : List String := paragraph7 ++ paragraph8
abbrev zavaAfter (days : Nat) : Bool := decide (1 ≤ days)
abbrev rendersPartnerImpure (female discharged : Bool) := female && discharged

theorem textualCase  :
    ((words.drop 0).take 8 = ["ואין", "לי", "אלא", "שלשה", "ימים", "שני", "ימים", "מנין"]) ∧
    (zavaAfter 3 = true ∧ zavaAfter 2 = true ∧ zavaAfter 1 = true ∧ zavaAfter 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 23).take 10 = ["היא", "מטמאה", "את", "בועלה", "ואין", "הזב", "מטמא", "מה", "שהוא", "בועל"]) ∧
    (rendersPartnerImpure true true = true ∧ rendersPartnerImpure false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ZavaRendersHerPartnerImpure
