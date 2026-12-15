import VerifiedTalmud.Catalog
/-! 51a:7–8. The first flag says coins were paid, the second that redemption was by note, slaves, land or consecrated items. He owes the five sela but the son is not redeemed. The first flag says the father set aside the coins, the second that he delivered them to the priest. Until delivery he bears the loss: “shall be yours … you shall surely redeem”. -/
namespace Talmud.RedemptionByNoteDoesNotRedeem
open Catalog

def paragraph7 : List String := ["מתני׳", "אין", "פודין", "לא", "בעבדים", "ולא", "בשטרות", "ולא", "בקרקעות", "ולא", "בהקדשות", "כתב", "לכהן", "שהוא", "חייב", "ליתן", "חמשה", "סלעים", "חייב", "ליתן", "לו", "ובנו", "אינו", "פדוי", "לפיכך", "אם", "רצה", "הכהן", "ליתן", "לו", "במתנה", "רשאי"]
def paragraph8 : List String := ["המפריש", "פדיון", "בנו", "ואבד", "חייב", "באחריותו", "שנאמר", "(במדבר", "יח,", "ט)", "יהיה", "לך", "ופדה", "תפדה:"]

def words : List String := paragraph7 ++ paragraph8
abbrev sonRedeemed (paidCoins usedNoteOrLand : Bool) : Bool := paidCoins && !usedNoteOrLand
abbrev liableForLoss (designated delivered : Bool) : Bool := designated && !delivered

theorem textualCase  :
    ((words.drop 11).take 13 = ["כתב", "לכהן", "שהוא", "חייב", "ליתן", "חמשה", "סלעים", "חייב", "ליתן", "לו", "ובנו", "אינו", "פדוי"]) ∧
    (sonRedeemed false true = false ∧ sonRedeemed true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 32).take 6 = ["המפריש", "פדיון", "בנו", "ואבד", "חייב", "באחריותו"]) ∧
    (liableForLoss a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RedemptionByNoteDoesNotRedeem
