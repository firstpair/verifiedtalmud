import VerifiedTalmud.Catalog
/-! 36a:1–2. The flag says the offering is a leper’s. A leper’s sin and guilt offerings need no intention of atonement, so the priest may sprinkle them; other offerings that need intention would be a benefit. Rav Shimi bar Abba, who raises the objection, has no catalog entry and is not named. The first flag says the offering is a leper’s, the second that the owner is an adult. A leper brings them whether adult or minor, so the minor, who has no intention, shows none is required. -/
namespace Talmud.PriestSprinklesLepersOfferings
open Catalog

def paragraph1 : List String := ["מתיב", "רב", "שימי", "בר", "אבא", "אם", "היה", "כהן", "יזרוק", "עליו", "דם", "חטאתו", "ודם", "אשמו"]
def paragraph2 : List String := ["דם", "חטאתו", "של", "מצורע", "ודם", "אשמו", "של", "מצורע", "דכתיב", "(ויקרא", "יד,", "ב)", "זאת", "תהיה", "תורת", "המצורע", "בין", "גדול", "ובין", "קטן"]

def words : List String := paragraph1 ++ paragraph2
abbrev requiresIntent (leper : Bool) : Bool := !leper
abbrev maySprinkle (intent : Bool) : Bool := !intent
abbrev brings (leper adult : Bool) : Bool := leper || adult

theorem textualCase  :
    ((words.drop 5).take 9 = ["אם", "היה", "כהן", "יזרוק", "עליו", "דם", "חטאתו", "ודם", "אשמו"]) ∧
    (maySprinkle (requiresIntent true) = true ∧ maySprinkle (requiresIntent false) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 26).take 8 = ["זאת", "תהיה", "תורת", "המצורע", "בין", "גדול", "ובין", "קטן"]) ∧
    (brings true a = true ∧ brings false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PriestSprinklesLepersOfferings
