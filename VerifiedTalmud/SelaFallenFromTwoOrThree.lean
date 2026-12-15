import VerifiedTalmud.Catalog
/-! 26b:1–2. He must: the loser has not despaired, as he can accuse the only other person. He need not: the loser despairs, as each of the other two would deny taking it. -/
namespace Talmud.SelaFallenFromTwoOrThree
open Catalog

def paragraph1 : List String := ["שנפל", "משנים", "חייב", "להחזיר", "מאי", "טעמא", "ההוא", "דנפל", "מיניה", "לא", "מיאש", "מימר", "אמר", "מכדי", "איניש", "אחרינא", "לא", "הוה", "בהדאי", "אלא", "האי", "נקיטנא", "ליה", "ואמינא", "ליה", "אנת", "הוא", "דשקלתיה"]
def paragraph2 : List String := ["בשלשה", "אינו", "חייב", "להחזיר", "מאי", "טעמא", "ההוא", "דנפל", "מיניה", "ודאי", "מיאש", "מימר", "אמר", "מכדי", "תרי", "הוו", "בהדאי", "אי", "נקיטנא", "להאי", "אמר", "לא", "שקלתיה", "ואי", "נקיטנא", "להאי", "אמר", "לא", "שקלתיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev mustReturn (present : Nat) : Bool := decide (present ≤ 2)

theorem textualCase  :
    ((words.drop 0).take 4 = ["שנפל", "משנים", "חייב", "להחזיר"]) ∧
    (mustReturn 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 28).take 4 = ["בשלשה", "אינו", "חייב", "להחזיר"]) ∧
    (mustReturn 3 = false ∧ mustReturn (n + 3) = false) := by
  refine ⟨by decide, ?_⟩
  simp [mustReturn]

end Talmud.SelaFallenFromTwoOrThree
