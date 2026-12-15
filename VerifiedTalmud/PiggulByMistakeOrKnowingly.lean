import VerifiedTalmud.Catalog
/-! 49a:5–8. The first flag marks a priest who knew it was a sin offering, the second one who mistook it for a peace offering. Rava infers that uprooting by mistake is uprooting, so the offering is piggul when he was mistaken. The flags are as before. Abaye says the baraita speaks of one who knew it was a sin offering and thought it permitted, so it is piggul for that reason, and nothing follows about a mistake. -/
namespace Talmud.PiggulByMistakeOrKnowingly
open Catalog

def paragraph5 : List String := ["אמר", "רבא", "ומותבינן", "אשמעתין", "הכהנים", "שפיגלו", "במקדש", "מזידין", "חייבין", "הא", "שוגגין", "פטורין", "ותני", "עלה", "פיגולן", "פיגול"]
def paragraph6 : List String := ["היכי", "דמי", "אילימא", "דידע", "דחטאת", "היא", "וקא", "מחשב", "בה", "לשום", "שלמים", "האי", "שוגגין", "מזידין", "הוו"]
def paragraph7 : List String := ["אלא", "לאו", "דכסבור", "שלמים", "הוא", "וקא", "מחשב", "בה", "לשום", "שלמים", "וקתני", "פיגולן", "פיגול", "אלמא", "עקירה", "בטעות", "הויא", "עקירה"]
def paragraph8 : List String := ["אמר", "לי'", "אביי", "לעולם", "דידע", "דחטאת", "היא", "וקא", "מחשב", "בה", "לשום", "שלמים", "ובאומר", "מותר"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev piggulTakes (knewItWasASinOffering mistaken : Bool) : Bool := knewItWasASinOffering || mistaken

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 51).take 1 = ["אביי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 44).take 5 = ["אלמא", "עקירה", "בטעות", "הויא", "עקירה"]) ∧
    (piggulTakes k true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 52).take 11 = ["לעולם", "דידע", "דחטאת", "היא", "וקא", "מחשב", "בה", "לשום", "שלמים", "ובאומר", "מותר"]) ∧
    (piggulTakes true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PiggulByMistakeOrKnowingly
