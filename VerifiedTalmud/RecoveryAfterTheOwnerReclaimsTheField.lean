import VerifiedTalmud.Catalog
/-! 95b:1–2. Model eligibility of the asset class, leaving the order of collection aside. Only on encumbered assets does the distinction affect recovery. The owner recovers both land and improvements. The loss provides an inadvertent case only on the proposed assumption that the buyer lacked knowledge. -/
namespace Talmud.RecoveryAfterTheOwnerReclaimsTheField
open Catalog

def paragraph1 : List String := ["גובה", "את", "הקרן", "מנכסים", "משועבדים", "ואת", "השבח", "מנכסים", "בני", "חורין", "דאתא", "בעל", "ארעא", "ושקיל", "ארעיה", "ושבחיה"]
def paragraph2 : List String := ["מאי", "לאו", "בעם", "הארץ", "דלא", "ידע", "דקרקע", "נגזלת", "או", "אינה", "נגזלת", "ואפי'", "הכי", "קאתי", "בעל", "קרקע", "ושקיל", "לארעא", "ושבחה", "ושמע", "מינה", "בשוגג", "נמי", "קניס", "אמרי", "לא", "בלוקח", "תלמיד", "חכם", "וידע"]

def words : List String := paragraph1 ++ paragraph2
abbrev recover160 (principal free : Bool) := principal || free
abbrev evidence160 (knows loses : Bool) := !knows && loses

theorem textualCase (f : Bool) :
    ((words.drop 0).take 10 = ["גובה", "את", "הקרן", "מנכסים", "משועבדים", "ואת", "השבח", "מנכסים", "בני", "חורין"]) ∧
    (recover160 true f ≠ recover160 false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (k : Bool) :
    ((words.drop 35).take 5 = ["ושמע", "מינה", "בשוגג", "נמי", "קניס"] ∧
     (words.drop 40).take 6 = ["אמרי", "לא", "בלוקח", "תלמיד", "חכם", "וידע"]) ∧
    (evidence160 k true = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.RecoveryAfterTheOwnerReclaimsTheField
