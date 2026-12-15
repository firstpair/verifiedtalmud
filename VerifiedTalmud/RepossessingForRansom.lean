import VerifiedTalmud.Catalog
/-! 40a:16–17. The flags mark a payment that brings atonement and a payment owed to another person. Valuations bring no atonement and are repossessed; sin and guilt offerings atone and are left to the owner. Ransom atones but is paid to another person, so the payer treats it as a money debt and not as owed to Heaven; on this side the court repossesses. -/
namespace Talmud.RepossessingForRansom
open Catalog

def paragraph16 : List String := ["אדיתיב", "וקא", "מעיין", "בה", "א\"ל", "תנן", "חייבי", "ערכין", "ממשכנין", "אותן", "חייבי", "חטאות", "ואשמות", "אין", "ממשכנין", "אותן", "חייבי", "כופרין", "מאי"]
def paragraph17 : List String := ["כיון", "דכפרה", "הוא", "כחטאת", "ואשם", "דמי", "מחמר", "חמיר", "עילויה", "ולא", "בעי", "משכוניה", "או", "דלמא", "כיון", "דלחבריה", "הוא", "דבעי", "מיתבא", "ליה", "ממונא", "הוא", "ולא", "לגבוה", "הוא", "ולא", "חמיר", "עליה", "ובעי", "משכוניה"]

def words : List String := paragraph16 ++ paragraph17
abbrev repossess (forAtonement toAnotherPerson : Bool) : Bool := !forAtonement || toAnotherPerson

theorem textualCase  :
    ((words.drop 6).take 9 = ["חייבי", "ערכין", "ממשכנין", "אותן", "חייבי", "חטאות", "ואשמות", "אין", "ממשכנין"]) ∧
    (repossess false false = true ∧ repossess true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 5 = ["ממונא", "הוא", "ולא", "לגבוה", "הוא"]) ∧
    (repossess true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RepossessingForRansom
