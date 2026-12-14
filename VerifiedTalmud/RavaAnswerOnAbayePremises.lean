import VerifiedTalmud.Catalog
/-! 3b:18–19. Separate making a conditional reply from accepting its premises. Model endorsement through this route as requiring both. Even with the conditional answer established, endorsement through that argument depends on adopting the premise. -/
namespace Talmud.RavaAnswerOnAbayePremises
open Catalog

def paragraph18 : List String := ["אביי", "לא", "אמר", "כרב", "אשי", "לא", "סבירא", "ליה", "הא", "דרבא", "אלא", "רבא", "מאי", "טעמא", "לא", "אמר", "כשמעתיה"]
def paragraph19 : List String := ["לדבריו", "דאביי", "קאמר", "וליה", "לא", "סבירא", "ליה:"]

def words : List String := paragraph18 ++ paragraph19
abbrev accepts (owns conditionalAnswer : Bool) := owns && conditionalAnswer

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 11).take 1 = ["רבא"]) else
  false

theorem textualCase (reply : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 7 = ["אלא", "רבא", "מאי", "טעמא", "לא", "אמר", "כשמעתיה"] ∧
     (words.drop 17).take 7 = ["לדבריו", "דאביי", "קאמר", "וליה", "לא", "סבירא", "ליה:"]) ∧
    (accepts false reply = false) := by
  refine ⟨by decide, ?_⟩
  cases reply <;> decide

theorem consequence (own : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 7 = ["לדבריו", "דאביי", "קאמר", "וליה", "לא", "סבירא", "ליה:"]) ∧
    (accepts own true = true ↔ own = true) := by
  refine ⟨by decide, ?_⟩
  cases own <;> decide

end Talmud.RavaAnswerOnAbayePremises
