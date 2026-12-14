import VerifiedTalmud.Catalog
/-! 72a:6–8. The first flag says the thief could have been killed. The third flag is Rav’s view that the exemption covers goods he took. The Mishnah speaks of breaking. The objection reads it as exempting breakage only. -/
namespace Talmud.TunnelThiefWhoTook
open Catalog

def paragraph6 : List String := ["והאלהים", "אמר", "רב", "אפילו", "נטל", "דהא", "יש", "לו", "דמים", "ונאנסו", "חייב", "אלמא", "ברשותיה", "קיימי", "הכא", "נמי", "ברשותיה", "קיימי"]
def paragraph7 : List String := ["ולא", "היא", "כי", "אוקמינא", "רחמנא", "ברשותיה", "לענין", "אונסין", "אבל", "לענין", "מקנא", "ברשותיה", "דמרייהו", "קיימי", "מידי", "דהוה", "אשואל"]
def paragraph8 : List String := ["תנן", "בא", "במחתרת", "ושיבר", "את", "החבית", "יש", "לו", "דמים", "חייב", "אין", "לו", "דמים", "פטור", "טעמא", "דשיבר", "דכי", "אין", "לו", "דמים", "פטור", "הא", "נטל", "לא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev exemptFromPayment (noBloodGuilt broke likeRav : Bool) := noBloodGuilt && (broke || likeRav)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 4 = ["אמר", "רב", "אפילו", "נטל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 3).take 2 = ["אפילו", "נטל"]) ∧
    (exemptFromPayment true false r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 49).take 10 = ["טעמא", "דשיבר", "דכי", "אין", "לו", "דמים", "פטור", "הא", "נטל", "לא"]) ∧
    (exemptFromPayment true true r = true ∧ exemptFromPayment true false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TunnelThiefWhoTook
