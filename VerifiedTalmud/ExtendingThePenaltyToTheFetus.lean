import VerifiedTalmud.Catalog
/-! 2b:1–2. Represent the proposed pregnant-animal arrangement. The first component is the primary penalty and the second its extension. Consider only liability derived from the mother under this answer. -/
namespace Talmud.ExtendingThePenaltyToTheFetus
open Catalog

def paragraph1 : List String := ["מאי", "לאו", "אעובר", "לא", "אבהמה"]
def paragraph2 : List String := ["והא", "דמיו", "קתני", "תני", "דמיה", "והא", "נותן", "כל", "דמיו", "לכהן", "קתני", "ואי", "בהמה", "כהן", "מאי", "עבידתיה", "הכא", "במאי", "עסקינן", "כגון", "דיהיב", "ליה", "בהמה", "מעברתא", "לפטומה", "דמיגו", "דקנסינן", "ליה", "אבהמה", "קנסינן", "ליה", "אעובר"]

def words : List String := paragraph1 ++ paragraph2
abbrev penalty (pregnant maternal : Bool) := (maternal, pregnant && maternal)

theorem textualCase (p : Bool) :
    ((words.drop 0).take 5 = ["מאי", "לאו", "אעובר", "לא", "אבהמה"] ∧
     (words.drop 24).take 6 = ["כגון", "דיהיב", "ליה", "בהמה", "מעברתא", "לפטומה"]) ∧
    ((penalty p true).2 = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p m : Bool) :
    ((words.drop 30).take 7 = ["דמיגו", "דקנסינן", "ליה", "אבהמה", "קנסינן", "ליה", "אעובר"]) ∧
    ((penalty p m).2 = true → (penalty p m).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

end Talmud.ExtendingThePenaltyToTheFetus
