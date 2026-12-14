import VerifiedTalmud.Catalog
/-! 30b:12–13. First flag: the lender is a gentile; second: the creditor acquires the pledge retroactively from the loan. Then the leaven was a gentile’s throughout Passover and is permitted; when a Jew lent a gentile, it was the Jew’s and is forbidden. Abaye holds the creditor collects retroactively; Rava holds he collects from now on. -/
namespace Talmud.CreditorCollectsRetroactively
open Catalog

def paragraph12 : List String := ["מתני׳", "נכרי", "שהלוה", "את", "ישראל", "על", "חמצו", "אחר", "הפסח", "מותר", "בהנאה", "וישראל", "שהלוה", "את", "נכרי", "על", "חמצו", "אחר", "הפסח", "אסור", "בהנאה:"]
def paragraph13 : List String := ["גמ׳", "איתמר", "בעל", "חוב", "אביי", "אמר", "למפרע", "הוא", "גובה", "ורבא", "אמר", "מכאן", "ולהבא", "הוא", "גובה", "כל", "היכא", "דאקדיש", "לוה", "וזבין", "לוה", "כולי", "עלמא", "לא", "פליגי", "דאתי", "מלוה", "וטריף"]

def words : List String := paragraph12 ++ paragraph13
abbrev gentileOwnedInPesach (lenderGentile retroactive : Bool) : Bool := if retroactive then lenderGentile else !lenderGentile
abbrev retro (p : Person) : Bool := decide (p = «abaye»)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 25).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 30).take 1 = ["ורבא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 10 = ["נכרי", "שהלוה", "את", "ישראל", "על", "חמצו", "אחר", "הפסח", "מותר", "בהנאה"]) ∧
    (gentileOwnedInPesach true true = true ∧ gentileOwnedInPesach false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 25).take 5 = ["אביי", "אמר", "למפרע", "הוא", "גובה"]) ∧
    (retro «abaye» = true ∧ retro «rava» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CreditorCollectsRetroactively
