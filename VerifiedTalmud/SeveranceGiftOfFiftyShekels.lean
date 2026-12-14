import VerifiedTalmud.Catalog
/-! 17a:13–14. The flags record a derivation from valuations and the choice of its largest sum. Rabbi Shimon derives “giving” from valuations and takes fifty shekels, not the smallest valuation of three, because “as the Lord your God has blessed you” is written. A derivation from the slave would yield thirty shekels; Rabbi Shimon instead derives “severance” from “severance” and keeps the analogy from valuations. -/
namespace Talmud.SeveranceGiftOfFiftyShekels
open Catalog

def paragraph13 : List String := ["ר'", "שמעון", "אומר", "חמשים", "כחמשים", "שבערכין", "מאי", "טעמיה", "דרבי", "שמעון", "גמר", "נתינה", "נתינה", "מערכין", "מה", "להלן", "חמשים", "אף", "כאן", "חמשים", "ואימא", "בפחות", "שבערכין", "אשר", "ברכך", "יי'", "אלהיך", "כתיב"]
def paragraph14 : List String := ["ונילף", "נתינה", "נתינה", "מעבד", "מה", "להלן", "שלשים", "אף", "כאן", "שלשים", "חדא", "דתפשתה", "מרובה", "לא", "תפשתה", "ועוד", "עבד", "מעבד", "הוה", "ליה", "למילף", "ר'", "שמעון", "מיכה", "מיכה", "גמר"]

def words : List String := paragraph13 ++ paragraph14
abbrev giftShekels (fromValuations largest : Bool) : Nat := if fromValuations then (if largest then 50 else 3) else 30

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 3 = ["שמעון", "אומר", "חמשים"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 3 = ["חמשים", "כחמשים", "שבערכין"]) ∧
    (giftShekels true true = 50 ∧ giftShekels true false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 32).take 6 = ["מה", "להלן", "שלשים", "אף", "כאן", "שלשים"]) ∧
    (giftShekels false b = 30) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SeveranceGiftOfFiftyShekels
