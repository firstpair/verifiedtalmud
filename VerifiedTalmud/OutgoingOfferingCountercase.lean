import VerifiedTalmud.Catalog
/-! 32b:5. The report rules out an outgoing consignment with no offering at all. The text gives no generation number for the speaker. The stated necessity forces an offering for outgoing goods while the converse is underdetermined. Either direction satisfies the condition when an offering is present. -/
namespace Talmud.OutgoingOfferingCountercase
open Catalog

def words : List String := ["והיוצא", "אסור", "מפני", "שהוא", "כזבחי", "מתים:", "מ\"ט", "אי", "אפשר", "דליכא", "תקרובת", "עבודת", "כוכבים", "מני", "רבי", "יהודה", "בן", "בתירא", "היא"]

def possible (outgoing offering : Bool) := !outgoing || offering

theorem textualCase (outFlag offFlag : Bool) :
    ((words.drop 7).take 12 = ["אי", "אפשר", "דליכא", "תקרובת", "עבודת", "כוכבים", "מני", "רבי", "יהודה", "בן", "בתירא", "היא"]) ∧
    (possible outFlag offFlag = false ↔ outFlag = true ∧ offFlag = false) := by
  refine ⟨by decide, ?_⟩
  cases outFlag <;> cases offFlag <;> decide

theorem consequence (x : Bool) :
    ((words.drop 0).take 6 = ["והיוצא", "אסור", "מפני", "שהוא", "כזבחי", "מתים:"] ∧
     (words.drop 7).take 6 = ["אי", "אפשר", "דליכא", "תקרובת", "עבודת", "כוכבים"]) ∧
    (possible x true = true ∧ (possible true x = true ↔ x = true)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.OutgoingOfferingCountercase
