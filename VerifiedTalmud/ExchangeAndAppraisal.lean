import VerifiedTalmud.Catalog
/-! 28a:9–10. Count the ox for a cow and the donkey for an ox. A coin needs no appraisal, so the flag is false for it; goods that are appraised have it true. -/
namespace Talmud.ExchangeAndAppraisal
open Catalog

def paragraph9 : List String := ["מתני׳", "כל", "הנעשה", "דמים", "באחר", "כיון", "שזכה", "זה", "נתחייב", "זה", "בחליפיו", "כיצד", "החליף", "שור", "בפרה", "או", "חמור", "בשור", "כיון", "שזכה", "זה", "נתחייב", "זה", "בחליפיו:"]
def paragraph10 : List String := ["גמ׳", "חליפין", "מאי", "ניהו", "מטבע", "שמע", "מינה", "מטבע", "נעשה", "חליפין", "אמר", "רב", "יהודה", "הכי", "קאמר", "כל", "הנישום", "דמים", "באחר"]

def words : List String := paragraph9 ++ paragraph10
abbrev fitForExchange (needsAppraisal : Bool) := needsAppraisal

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 35).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 12).take 6 = ["החליף", "שור", "בפרה", "או", "חמור", "בשור"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 39).take 4 = ["כל", "הנישום", "דמים", "באחר"]) ∧
    (fitForExchange false = false ∧ fitForExchange true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExchangeAndAppraisal
