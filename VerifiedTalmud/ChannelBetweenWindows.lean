import VerifiedTalmud.Catalog
/-! 87a:14–15. Measure the channel in handbreadths. The first opinion sets the limit at three and the second at four. Rav Dimi reports the rule in Rabbi Yoḥanan’s name. The number four is written as a numeral letter in the text. -/
namespace Talmud.ChannelBetweenWindows
open Catalog

def paragraph14 : List String := ["תניא", "אידך", "אמת", "המים", "העוברת", "בין", "החלונות", "פחות", "מג'", "משלשל", "דלי", "וממלא", "ג'", "אין", "משלשל", "דלי", "וממלא", "רשב\"ג", "אומר", "פחות", "מד'", "משלשל", "דלי", "וממלא", "ד'", "אין", "משלשל", "דלי", "וממלא"]
def paragraph15 : List String := ["במאי", "עסקינן", "אילימא", "באמת", "המים", "גופה", "ואלא", "הא", "דכי", "אתא", "רב", "דימי", "אמר", "ר'", "יוחנן", "אין", "כרמלית", "פחותה", "מד'"]

def words : List String := paragraph14 ++ paragraph15
def karmelit (w : Nat) := 4 ≤ w

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 40).take 1 = ["דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 43).take 1 = ["יוחנן"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 3 = ["משלשל", "דלי", "וממלא"]) ∧
    (w < 3 → w < 4 ∧ ¬ karmelit w) := by
  refine ⟨by decide, ?_⟩
  unfold karmelit
  omega

theorem consequence (w : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 44).take 3 = ["אין", "כרמלית", "פחותה"]) ∧
    (¬ karmelit w ↔ w < 4) := by
  refine ⟨by decide, ?_⟩
  unfold karmelit
  omega

end Talmud.ChannelBetweenWindows
