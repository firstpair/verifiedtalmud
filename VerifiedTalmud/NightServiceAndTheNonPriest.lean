import VerifiedTalmud.Catalog
/-! 27b:3–5. The first flag marks a service valid at night, the second one that is the start or end of the day’s service. A night service that is neither is not barred to non-priests. Rabbi Asi citing Rabbi Yoḥanan shows that removing the ashes begins the day’s service, so although done at night it stays barred to non-priests. -/
namespace Talmud.NightServiceAndTheNonPriest
open Catalog

def paragraph3 : List String := ["מתקיף", "לה", "ר'", "זירא", "וכי", "יש", "לך", "עבודה", "שכשירה", "בלילה", "ופסולה", "בזר"]
def paragraph4 : List String := ["ולא", "והרי", "אברים", "ופדרים", "סוף", "עבודה", "דיממא", "היא"]
def paragraph5 : List String := ["והרי", "תרומת", "הדשן", "תחלת", "עבודה", "דיממא", "היא", "דא\"ר", "אסי", "א\"ר", "יוחנן", "קידש", "ידיו", "לתרומת", "הדשן", "למחר", "אינו", "צריך", "לקדש", "שכבר", "קידש", "מתחלת", "עבודה", "ואלא", "קשיא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev nonPriestBarred (validAtNight startOrEndOfDay : Bool) : Bool := !validAtNight || startOrEndOfDay

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 2 = ["ר'", "זירא"]) else
  if p = «rabbi-assi» then decide ((words.drop 28).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 1 = ["יוחנן"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 8 = ["וכי", "יש", "לך", "עבודה", "שכשירה", "בלילה", "ופסולה", "בזר"]) ∧
    (nonPriestBarred n false = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 8 = ["קידש", "ידיו", "לתרומת", "הדשן", "למחר", "אינו", "צריך", "לקדש"]) ∧
    (nonPriestBarred true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NightServiceAndTheNonPriest
