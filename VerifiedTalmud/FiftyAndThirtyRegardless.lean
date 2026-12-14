import VerifiedTalmud.Catalog
/-! 40b:2. Kind 0 is the fine for a virgin and kind 1 the payment for a slave. The flag marks a flawed victim. The fixed thirty is paid for a healthy slave and for one covered with boils alike, so a fixed amount need not match the damage. -/
namespace Talmud.FiftyAndThirtyRegardless
open Catalog

def words : List String := ["אלא", "א\"ר", "זירא", "אילו", "באו", "עליה", "שנים", "אחד", "כדרכה", "ואחד", "שלא", "כדרכה", "יאמרו", "בעל", "שלימה", "חמשים", "בעל", "פגומה", "חמשים", "א\"ל", "אביי", "אי", "הכי", "גבי", "עבד", "נמי", "יאמרו", "עבד", "בריא", "שלשים", "עבד", "מוכה", "שחין", "שלשים"]

abbrev payment (kind : Nat) (flawed : Bool) : Nat := if kind = 0 then 50 else 30

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 1 = ["זירא"]) else
  if p = «abaye» then decide ((words.drop 20).take 1 = ["אביי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 6 = ["בעל", "שלימה", "חמשים", "בעל", "פגומה", "חמשים"]) ∧
    (payment 0 true = 50 ∧ payment 0 f = payment 0 true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 27).take 7 = ["עבד", "בריא", "שלשים", "עבד", "מוכה", "שחין", "שלשים"]) ∧
    (payment 1 f = 30 ∧ payment 1 f < payment 0 f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FiftyAndThirtyRegardless
