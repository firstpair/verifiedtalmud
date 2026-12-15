import VerifiedTalmud.Catalog
/-! 79b:7–8. Death 1 is stoning, 2 burning. All are judged by the more lenient; Rabbi Shimon holds burning more severe, so stoning; the Sages the reverse. Rabbi Shimon of the mishna is Rabbi Shimon bar Yoḥai. Burning was given to a priest’s daughter who committed adultery, more than to an ordinary adulteress, so it is the harsher death. -/
namespace Talmud.StoningOrBurningForTheMixed
open Catalog

def paragraph7 : List String := ["כל", "חייבי", "מיתות", "שנתערבו", "זה", "בזה", "נידונין", "בקלה", "הנסקלין", "בנשרפין", "ר'", "שמעון", "אומר", "נידונין", "בסקילה", "שהשריפה", "חמורה", "וחכמים", "אומרים", "נידונין", "בשריפה", "שהסקילה", "חמורה"]
def paragraph8 : List String := ["אמר", "להן", "ר\"ש", "אילו", "לא", "היתה", "שריפה", "חמורה", "לא", "נתנה", "לבת", "כהן", "שזנתה", "אמרו", "לו", "אילו", "לא", "היתה", "סקילה", "חמורה", "לא", "נתנה", "למגדף", "ולעובד", "עבודת", "כוכבים"]

def words : List String := paragraph7 ++ paragraph8
abbrev judgedBy (followsShimon : Bool) : Nat := if followsShimon then 1 else 2
abbrev harsher (burningHarsher : Bool) : Nat := if burningHarsher then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 3 = ["ר'", "שמעון", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 7 = ["ר'", "שמעון", "אומר", "נידונין", "בסקילה", "שהשריפה", "חמורה"]) ∧
    (judgedBy true = 1 ∧ judgedBy false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 26).take 10 = ["אילו", "לא", "היתה", "שריפה", "חמורה", "לא", "נתנה", "לבת", "כהן", "שזנתה"]) ∧
    (harsher true = 2 ∧ judgedBy true ≠ harsher true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoningOrBurningForTheMixed
