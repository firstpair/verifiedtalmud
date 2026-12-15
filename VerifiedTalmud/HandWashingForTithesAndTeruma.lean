import VerifiedTalmud.Catalog
/-! 18b:5–7. Foods coded 1 non-sacred, 2 tithe, 3 teruma or first fruits; Bikkurim requires washing only for teruma and first fruits. Our mishna requires washing for non-sacred food and tithes; Bikkurim does not; the conflict is exactly at codes 1 and 2. -/
namespace Talmud.HandWashingForTithesAndTeruma
open Catalog

def paragraph5 : List String := ["גמ׳", "חולין", "ומעשר", "מי", "בעו", "נטילת", "ידים"]
def paragraph6 : List String := ["ורמינהי", "התרומה", "והביכורים", "חייבין", "עליהן", "מיתה", "וחומש", "ואסור", "לזרים", "והן", "נכסי", "כהן", "ועולין", "באחד", "ומאה", "וטעונין", "נטילת", "ידים", "והערב", "שמש", "הרי", "אלו", "בתרומה", "וביכורים", "מה", "שאין", "כן", "במעשר", "וכל", "שכן", "בחולין"]
def paragraph7 : List String := ["קשיא", "מעשר", "אמעשר", "קשיא", "חולין", "אחולין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev washBeforeEating (k : Nat) : Bool := decide (k ≥ 1)
abbrev washPerBikkurim (k : Nat) : Bool := decide (k ≥ 3)

theorem textualCase  :
    ((words.drop 22).take 13 = ["וטעונין", "נטילת", "ידים", "והערב", "שמש", "הרי", "אלו", "בתרומה", "וביכורים", "מה", "שאין", "כן", "במעשר"]) ∧
    (washPerBikkurim 3 = true ∧ washPerBikkurim 2 = false ∧ washPerBikkurim 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 6 = ["קשיא", "מעשר", "אמעשר", "קשיא", "חולין", "אחולין"]) ∧
    (washBeforeEating 2 ≠ washPerBikkurim 2 ∧ washBeforeEating 1 ≠ washPerBikkurim 1 ∧ washBeforeEating 3 = washPerBikkurim 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandWashingForTithesAndTeruma
