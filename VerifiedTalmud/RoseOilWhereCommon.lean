import VerifiedTalmud.Catalog
/-! 111b:3. Rav permits only where rose oil is common, and in his place it was common. The flag marks a place where rose oil is common. Rabbi Shimon is cited here by abbreviation and is modeled only as a rule. -/
namespace Talmud.RoseOilWhereCommon
open Catalog

def words : List String := ["מאי", "הלכה", "כר'", "שמעון", "ולאו", "מטעמיה", "אילימא", "הלכה", "כר\"ש", "דשרי", "ולאו", "מטעמיה", "דאילו", "ר\"ש", "סבר", "מסי", "ורב", "סבר", "לא", "מסי", "וסבר", "רב", "לא", "מסי", "והא", "מדקתני", "בני", "מלכים", "סכין", "על", "גבי", "מכותיהן", "שמן", "וורד", "מכלל", "דמסי", "אלא", "הלכה", "כר\"ש", "דשרי", "ולאו", "מטעמיה", "דאילו", "ר\"ש", "סבר", "אף", "ע\"ג", "דלא", "שכיח", "שרי", "ורב", "סבר", "אי", "שכיח", "אין", "ואי", "לא", "שכיח", "לא", "ובאתרא", "דרב", "שכיח", "משחא", "דוורדא:"]

abbrev conditional (p : Person) : Bool := decide (p = «rav»)
abbrev ravPermits (common : Bool) := common
abbrev shimonPermits (_common : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 16).take 2 = ["ורב", "סבר"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 59).take 5 = ["ובאתרא", "דרב", "שכיח", "משחא", "דוורדא:"]) ∧
    (conditional «rav» = true ∧ ravPermits true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 45).take 14 = ["אף", "ע\"ג", "דלא", "שכיח", "שרי", "ורב", "סבר", "אי", "שכיח", "אין", "ואי", "לא", "שכיח", "לא"]) ∧
    (ravPermits c ≠ shimonPermits c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RoseOilWhereCommon
