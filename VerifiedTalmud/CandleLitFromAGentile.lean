import VerifiedTalmud.Catalog
/-! 53a:3–4. The first flag marks a Jew who lit the candle, the second a Jew who owned its source. One blesses when either is a Jew; over a gentile’s candle lit from a gentile one does not. The first flag marks that one blesses over a Jew’s candle lit from a gentile, the second that the reason for the exclusion is that the light did not rest. If that were the reason, the Jew’s candle lit from a gentile also did not rest. -/
namespace Talmud.CandleLitFromAGentile
open Catalog

def paragraph3 : List String := ["ת\"ר", "נכרי", "שהדליק", "מישראל", "וישראל", "שהדליק", "מנכרי", "מברכין", "עליו", "נכרי", "מנכרי", "אין", "מברכין", "עליו"]
def paragraph4 : List String := ["מ\"ש", "נכרי", "מנכרי", "דלא", "משום", "דלא", "שבת", "א\"ה", "ישראל", "מנכרי", "נמי", "הא", "לא", "שבת"]

def words : List String := paragraph3 ++ paragraph4
abbrev blessOver (lighterJew sourceJew : Bool) : Bool := lighterJew || sourceJew
abbrev objectionHolds (blessesJewFromGentile reasonNotRested : Bool) : Bool := blessesJewFromGentile && reasonNotRested

theorem textualCase (l : Bool) :
    ((words.drop 9).take 5 = ["נכרי", "מנכרי", "אין", "מברכין", "עליו"]) ∧
    (blessOver l false = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (r : Bool) :
    ((words.drop 22).take 6 = ["ישראל", "מנכרי", "נמי", "הא", "לא", "שבת"]) ∧
    (objectionHolds true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CandleLitFromAGentile
