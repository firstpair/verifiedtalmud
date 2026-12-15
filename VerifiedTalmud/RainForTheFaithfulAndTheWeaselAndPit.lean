import VerifiedTalmud.Catalog
/-! 8a:14–15. The flags mark that faithful people are present and that truth springs from the earth, as the verse says. Then righteousness looks down from heaven and rain falls. The weasel and the pit: one witness each, two in all. If one who trusts in a weasel and a pit is vindicated, how much more one who trusts in the Holy One. -/
namespace Talmud.RainForTheFaithfulAndTheWeaselAndPit
open Catalog

def paragraph14 : List String := ["אמר", "ר'", "אמי", "אין", "גשמים", "יורדין", "אלא", "בשביל", "בעלי", "אמנה", "שנאמר", "(תהלים", "פה,", "יב)", "אמת", "מארץ", "תצמח", "וצדק", "משמים", "נשקף"]
def paragraph15 : List String := ["וא\"ר", "אמי", "בא", "וראה", "כמה", "גדולים", "בעלי", "אמנה", "מניין", "מחולדה", "ובור", "ומה", "המאמין", "בחולדה", "ובור", "כך", "המאמין", "בהקב\"ה", "עאכ\"ו"]

def words : List String := paragraph14 ++ paragraph15
abbrev rainForFaithful (faithfulPresent truthSprings : Bool) : Bool := faithfulPresent && truthSprings
abbrev faithfulWitnesses (weasel pit : Nat) : Nat := weasel + pit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 2).take 1 = ["אמי"]) else
  false

theorem textualCase (f t : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 3).take 7 = ["אין", "גשמים", "יורדין", "אלא", "בשביל", "בעלי", "אמנה"]) ∧
    (rainForFaithful f t = true ↔ f = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

theorem consequence (w p : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 29).take 2 = ["מחולדה", "ובור"]) ∧
    (w = 1 → p = 1 → faithfulWitnesses w p = 2) := by
  refine ⟨by decide, ?_⟩
  unfold faithfulWitnesses
  omega

end Talmud.RainForTheFaithfulAndTheWeaselAndPit
