import VerifiedTalmud.Catalog
/-! 121a:15–16. Apply the same pair of conditions in the two stated cases. Use the catalog’s Rabbi Asi reading of the title. The rule concerns susceptibility to food impurity. Keep food designation fixed. The aligned explanation excludes reliance on the blood from this slaughter. -/
namespace Talmud.AsiOnIntentionAndExternalLiquid
open Catalog

def paragraph15 : List String := ["כיוצא", "בו", "השוחט", "בהמה:"]
def paragraph16 : List String := ["אמר", "רבי", "אסי", "שונין", "ישראל", "בטמאה", "ועובד", "כוכבים", "בטהורה", "צריכין", "מחשבה", "והכשר", "מים", "ממקום", "אחר"]

def words : List String := paragraph15 ++ paragraph16
abbrev requirements1273 (foodDesignated outsideLiquid : Bool) := foodDesignated && outsideLiquid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 5).take 2 = ["רבי", "אסי"]) else
  false

theorem textualCase (f l : Bool) :
    (inPassage «rabbi-assi» = true ∧
     (words.drop 4).take 15 = ["אמר", "רבי", "אסי", "שונין", "ישראל", "בטמאה", "ועובד", "כוכבים", "בטהורה", "צריכין", "מחשבה", "והכשר", "מים", "ממקום", "אחר"]) ∧
    (requirements1273 f l = true ↔ f = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-assi» = true ∧
     (words.drop 13).take 6 = ["צריכין", "מחשבה", "והכשר", "מים", "ממקום", "אחר"]) ∧
    (requirements1273 f true ≠ requirements1273 f false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AsiOnIntentionAndExternalLiquid
