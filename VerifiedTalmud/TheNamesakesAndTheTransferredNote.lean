import VerifiedTalmud.Catalog
/-! 116a:1–2. Take the passage’s precautions as premises and restrict possession to the four routes discussed. The remaining routes both support collection. Acquisition by delivery lets the second namesake collect. An original holder and a different transferee are indistinguishable by entitlement alone. -/
namespace Talmud.TheNamesakesAndTheTransferredNote
open Catalog

def paragraph1 : List String := ["למאי", "ניחוש", "לה", "אי", "לנפילה", "מזהר", "זהיר", "ביה", "אי", "לפקדון", "כיון", "דשמיה", "כשמיה", "לא", "מפקיד", "גביה"]
def paragraph2 : List String := ["מאי", "אמרת", "דלמא", "מסר", "ליה", "אותיות", "נקנות", "במסירה"]

def words : List String := paragraph1 ++ paragraph2
abbrev holder330 (original transfer loss deposit : Bool) := original || transfer || loss || deposit
abbrev entitled330 (original transfer : Bool) := original || transfer

theorem textualCase (o t : Bool) :
    ((words.drop 3).take 5 = ["אי", "לנפילה", "מזהר", "זהיר", "ביה"] ∧
     (words.drop 10).take 6 = ["כיון", "דשמיה", "כשמיה", "לא", "מפקיד", "גביה"]) ∧
    (holder330 o t false false = entitled330 o t) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases t <;> decide

theorem consequence  :
    ((words.drop 18).take 6 = ["דלמא", "מסר", "ליה", "אותיות", "נקנות", "במסירה"]) ∧
    (entitled330 false true = true ∧ entitled330 true false = entitled330 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheNamesakesAndTheTransferredNote
