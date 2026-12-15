import VerifiedTalmud.Catalog
/-! 50a:1–2. Model a split into two groups that preserves the required form. Ten introduces invocation of the divine name. The numbered identity of Adda bar Ahava remains open. Including the leader requires three per group. Addressing three others requires four per group. Only the former survives a split of six. -/
namespace Talmud.SixDinersAndTheInclusiveInvitation
open Catalog

def paragraph1 : List String := ["אף", "ברכו", "ומ\"מ", "נברך", "עדיף", "דאמר", "רב", "אדא", "בר", "אהבה", "אמרי", "בי", "רב", "תנינא", "ו'", "נחלקין", "עד", "י'"]
def paragraph2 : List String := ["אי", "אמרת", "בשלמא", "נברך", "עדיף", "מש\"ה", "נחלקין", "אלא", "א\"א", "ברכו", "עדיף", "אמאי", "נחלקין", "אלא", "לאו", "ש\"מ", "נברך", "עדיף", "ש\"מ"]

def words : List String := paragraph1 ++ paragraph2
abbrev twoGroups (minimum n : Nat) := 2*minimum ≤ n ∧ n < 10

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 2 = ["בי", "רב"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 14).take 4 = ["ו'", "נחלקין", "עד", "י'"]) ∧
    (twoGroups 3 n ↔ 6 ≤ n ∧ n ≤ 9) := by
  refine ⟨by decide, ?_⟩
  unfold twoGroups; omega

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 18).take 7 = ["אי", "אמרת", "בשלמא", "נברך", "עדיף", "מש\"ה", "נחלקין"]) ∧
    (twoGroups 3 6 ∧ ¬ twoGroups 4 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixDinersAndTheInclusiveInvitation
