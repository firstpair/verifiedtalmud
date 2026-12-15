import VerifiedTalmud.Catalog
/-! 89a:4–5. All five bringers would register one priest who has not yet performed the Paschal rite on their five animals. A Paschal lamb is eaten for one day and night, a peace offering for two days and one night; treating it as a Paschal lamb would cut short its eating time. -/
namespace Talmud.PaschalLambOrPeaceOfferingStipulation
open Catalog

def paragraph4 : List String := ["וניתי", "כל", "חמשה", "חד", "כהן", "דלא", "עבד", "פסח", "ונימני", "עילויה", "הני", "חמשה", "פסחים", "דממה", "נפשך", "איכא", "חד", "דלא", "עביד", "פסח", "וקא", "נפקי", "ביה"]
def paragraph5 : List String := ["אלא", "משום", "דקא", "ממעיט", "באכילת", "שלמים", "דאילו", "פסח", "ליום", "ולילה", "ואילו", "שלמים", "לשני", "ימים", "ולילה", "אחד"]

def words : List String := paragraph4 ++ paragraph5
abbrev perPriest (bringers priests : Nat) : Nat := bringers / priests
abbrev eatingDays (peace : Bool) : Nat := if peace then 2 else 1

theorem textualCase  :
    ((words.drop 0).take 8 = ["וניתי", "כל", "חמשה", "חד", "כהן", "דלא", "עבד", "פסח"]) ∧
    (perPriest 5 1 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 10 = ["דאילו", "פסח", "ליום", "ולילה", "ואילו", "שלמים", "לשני", "ימים", "ולילה", "אחד"]) ∧
    (eatingDays true = 2 ∧ eatingDays false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaschalLambOrPeaceOfferingStipulation
